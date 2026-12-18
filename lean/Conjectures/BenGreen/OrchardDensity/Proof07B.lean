import Conjectures.BenGreen.OrchardDensity.Proof07A

noncomputable section
section
namespace OrchardRoots.Net
open Finset
open scoped Classical
noncomputable section
open OrchardRoots.Metric
variable {α β ι : Type} {A : Finset α} {T U : Finset ι} {x y z : ι → α}
    {b : α → β} {m D K M C n k B : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def key (b : α → β) (x y z : ι → α) (i : ι) := (b (x i),b (y i),b (z i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pin (b : α → β) (x y z : ι → α) (i : ι) := (b (x i),y i,b (z i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pin_count (h : small A b D) (hy : ∀ i ∈ T, y i ∈ A) :
    (T.image (pin b x y z)).card ≤ D*(T.image (key b x y z)).card := by
  let g := fun p : β × α × β => (p.1,b p.2.1,p.2.2)
  have he : (T.image (pin b x y z)).image g = T.image (key b x y z) := by
    rw [image_image];rfl
  rw [← he]
  apply card_le_mul_card_image
  intro a _
  refine le_trans ?_ (h a.2.1)
  apply card_le_card_of_injOn (fun p : β × α × β => p.2.1)
  · intro p hp
    obtain ⟨hu,rfl⟩ := mem_filter.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨hy i hi,rfl⟩
  intro u hu v hv eq
  have e := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg (fun z => z.2.2) e
  exact Prod.ext h₁ (Prod.ext eq h₂)
end
end OrchardRoots.Net
end
section
namespace OrchardRoots.Net
open Finset
open scoped Classical
noncomputable section
open OrchardRoots.Metric
variable {α β ι : Type} {A : Finset α} {T U : Finset ι} {x y z : ι → α}
    {b : α → β} {m D K M C n k B : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bin_loss (h : small A b D) (hd : 0 < D) (hy : ∀ i ∈ T, y i ∈ A) :
    T.card ≤ m * (D*(T.image (key b x y z)).card) +
      (crowded m D (weight b) (weight b) x y z T).card := by
  let V := crowded m D (weight b) (weight b) x y z T
  let W := T \ V
  have sub : W ⊆ T := sdiff_subset
  have bound : W.card ≤ m*(W.image (pin b x y z)).card := by
    apply card_le_mul_card_image
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hi
    have he : (links D (weight b) (weight b) x z (pencil T y (y i)) i).card < m :=
      lt_of_not_ge (fun s => hn (mem_filter.mpr ⟨ht,s⟩))
    refine le_trans (card_le_card ?_) he.le
    intro j hj
    obtain ⟨hw,q⟩ := mem_filter.mp hj
    obtain ⟨e₁,e₂,e₃⟩ : b (x j) = b (x i) ∧ y j = y i ∧ b (z j) = b (z i) := by
      simpa only [pin,Prod.mk.injEq] using q
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub hw,e₂⟩,strong_of hd e₁.symm,strong_of hd e₃.symm⟩
  exact (card_le_card_sdiff_add_card (s := T) (t := V)).trans
    (Nat.add_le_add_right (bound.trans (Nat.mul_le_mul_left _
      ((card_le_card (image_mono _ sub)).trans (pin_count h hy)))) _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bin_align (h : small A b D) (hd : 0 < D) (hT : Unique A T x y z)
    (hn : 0 < n) (high : n^2 ≤ C*T.card)
    (cost : 2*C*m*D*(T.image (key b x y z)).card ≤ n^2) :
    ∃ U ⊆ T, n^2 ≤ 2*C*Fintype.card (Palette D m)*U.card ∧
      ∃ w : Fin m → ι → ι, Aligned T U x y z w := by
  refine match_rows (budget h) (budget h) hT.first hT.last hn ?_
  have e := bin_loss (b := b) (m := m) (x := x) (z := z) h hd hT.middle
  nlinarith only [Nat.mul_le_mul_left (2*C) e,cost,high]
end
end OrchardRoots.Net
end
section
namespace OrchardRoots.Net
open Finset
open scoped Classical
noncomputable section
open OrchardRoots.Metric Motion Sections
open OrchardRoots.Web OrchardRoots.Cross
open OMA.R_Green69_green_69_R1_H2_R1
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {m D K L M C n k B R : ℕ} {β : Type} {b : Motion.P → β}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tags (p : Marks) (b : Motion.P → β) (T : Finset Motion.Line) :=
  T.image (key b (slot p 1) (slot p 0) (slot p 2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem avoid_cost (k C D : ℕ) (kp : 0 < k) (cp : 0 < C) (dp : 0 < D) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {β : Type} {b : Motion.P → β} {A : Finset Motion.P}
      {T : Finset Motion.Line} {p : Marks} {n : ℕ},
    N ≤ A.card → A.card ≤ n → Green69.AtMostOnLine k A → Marked A T p →
    n^2 ≤ C*T.card → small A b D → avoids A A.card K 3 →
    n^2 < 2*C*(k+3)*D*(tags p b T).card := by
  let L := 2*C*Fintype.card (Palette D (k+3))
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨K,N,pk,h⟩ := aligned_sparse (Fin (k+3)) k L i j l
    (fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)) kp
    (by unfold L; exact Nat.mul_pos (by positivity) Fintype.card_pos) (by simp)
  refine ⟨K,N+1,pk,?_⟩
  intro β b A T p n big an cap o mass bins av
  by_contra! cost
  obtain ⟨U,ut,high,w,d⟩ := bin_align bins dp (from_marked o) (by omega : 0 < n)
    mass (m := k+3) cost
  obtain ⟨x,z,y,s,t⟩ := joins_to_table (0 : Fin (k+3)) o ut w d.slots d.diff
  exact (h (by omega) cap av t).not_ge ((Nat.pow_le_pow_left an _).trans high)
end
end OrchardRoots.Net
end
section
namespace OrchardRoots.Net
open Finset
open scoped Classical
noncomputable section
open OrchardRoots.Metric Motion Sections
open OrchardRoots.Web OrchardRoots.Cross
open OMA.R_Green69_green_69_R1_H2_R1
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {m D K L M C n k B R : ℕ} {β : Type} {b : Motion.P → β}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem size_le (cp : 0 < C) (o : Marked A T p) (mass : n^2 ≤ C*T.card) :
    n ≤ C*A.card := by
  have d := from_marked o
  have count : T.card ≤ A.card^2 := by
    rw [sq,←card_product]
    apply card_le_card_of_injOn (fun i => (slot p 1 i,slot p 2 i))
    · exact fun i hi => mem_product.mpr ⟨d.first i hi,d.last i hi⟩
    intro i hi j hj eq
    exact d.ends _ hi _ hj (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow]
  exact mass.trans (Nat.mul_le_mul (by nlinarith) count)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bin_loaded (k C D : ℕ) (kp : 0 < k) (cp : 0 < C) (dp : 0 < D) :
    ∃ M N : ℕ, 0 < M ∧ ∀ {β : Type} {b : Motion.P → β} {A : Finset Motion.P}
      {T : Finset Motion.Line} {p : Marks} {n : ℕ},
    N ≤ n → A.card ≤ n → Green69.AtMostOnLine k A → Marked A T p →
    n^2 ≤ C*T.card → small A b D →
    2*(C^2*(2*C))*(k+3)*D*(tags p b T).card ≤ n^2 →
    ∃ G : Curve, Irreducible G ∧ G.totalDegree = 3 ∧
      ∃ U ⊆ T, n^2 ≤ M*U.card ∧ ∀ l ∈ U, Contains A G l := by
  let R := C^2*(2*C)
  have rp : 0 < R := by unfold R;positivity
  obtain ⟨K,N,pk,h⟩ := avoid_cost k R D kp rp dp
  obtain ⟨M,L,pm,alt⟩ := Sections.altChoices k C K 3 kp cp pk
  refine ⟨C^2*M,C*(L+2*C*N),by positivity,?_⟩
  intro β b A T p n big an cap o mass bins cost
  have smallA := size_le cp o mass
  have lower := Nat.le_of_mul_le_mul_left (big.trans smallA) cp
  have up := Nat.pow_le_pow_left smallA 2
  rw [mul_pow] at up
  rcases alt (by omega) cap o ((Nat.pow_le_pow_left an 2).trans mass) with
    ⟨G,i,d,U,ut,count,c⟩ | ⟨V,va,W,wt,core,av⟩
  · refine ⟨G,i,d,U,ut,?_,c⟩
    rw [mul_assoc]
    exact up.trans (Nat.mul_le_mul_left _ count)
  have low : N ≤ V.card :=
    Nat.le_of_mul_le_mul_left (le_trans (by omega : 2*C*N ≤ A.card) core.size) (by positivity)
  have bound : n^2 ≤ R*W.card :=
    (up.trans (Nat.mul_le_mul_left _ core.count)).trans_eq (mul_assoc _ _ _).symm
  have sub : small V b D := fun a =>
    (card_le_card (filter_subset_filter _ va)).trans (bins a)
  have lost := h low ((card_le_card va).trans an) (fun _ ht => cap _ (ht.trans va))
    core.good bound sub av
  exfalso
  exact lost.not_ge ((Nat.mul_le_mul_left _
    (card_le_card (image_mono _ wt))).trans cost)
end
end OrchardRoots.Net
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardRoots.Net
open OrchardRoots.Metric Motion Sections OrchardRoots.Web OrchardRoots.Cross
open OMA.R_Green69_green_69_R1_H2_R1
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {m D K L M C n k B R b : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace F] {v : Motion.P → F} {q : F → F → F → Prop}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem small_comp {α β γ : Type} {S : Finset α} {f : α → β} {g : β → γ}
    (h : small S f M) (h' : small (S.image f) g D) : small S (g ∘ f) (M*D) := by
  intro a
  let X := S.filter fun i => (g ∘ f) i = a
  have hx : X.image f ⊆ (S.image f).filter fun y => g y = a := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  refine (card_le_mul_card_image X (f := f) M ?_).trans
    (Nat.mul_le_mul_left M ((card_le_card hx).trans (h' a)))
  exact fun p _ => (card_le_card (filter_subset_filter _ (show X ⊆ S from filter_subset ..))).trans
    (h p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [NormedSpace ℝ F] [ProperSpace F] in
theorem code_of_bound (d : RC.Net.Packing F (4*b) K) (hd : 2 ≤ D)
    (dn : D ≤ n) (an : A.card ≤ n) (o : Marked A T p)
    (hv : small A v M) (hq : RC.Net.Bound q b)
    (hh : ∀ l ∈ T, q (v (p l 0)) (v (p l 1)) (v (p l 2))) :
    ∃ u : Motion.P → ℕ × ℕ, small A u (M*D) ∧
      D^2*(tags p u T).card ≤ (3*K^3+1)*n^2 := by
  have e (i : Fin 3) (l) (hl : l ∈ T) : v (p l i) ∈ A.image v :=
    mem_image_of_mem _ ((o l hl).2.1 i).1
  let r := fun x y z => q y x z
  have he : RC.Net.Bound r b := by
    intro x y z x' y' z' h h'
    obtain ⟨s,t,u⟩ := hq _ _ _ _ _ _ h h'
    exact ⟨by rwa [add_comm],by rwa [add_comm],by rwa [add_comm]⟩
  obtain ⟨c,hc,t⟩ := RC.Net.partition d hd dn (A.image v) id
    (Function.injective_id.injOn) (card_image_le.trans an) T
    (fun l => v (p l 1)) (fun l => v (p l 0)) (fun l => v (p l 2)) (e 1) (e 0) (e 2) he hh
  refine ⟨c ∘ v,small_comp hv ?_,?_⟩
  · intro a
    convert hc a using 3
  unfold tags key slot
  simp only [Function.comp_apply]
  convert t using 4
end OrchardRoots.Net
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardRoots.Net
open OrchardRoots.Metric Motion Sections OrchardRoots.Web OrchardRoots.Cross
open OMA.R_Green69_green_69_R1_H2_R1
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {m D K L M C n k B R b : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace F] {v : Motion.P → F} {q : F → F → F → Prop}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem compression (h : D^2 * L ≤ B*n^2) (d : R*B ≤ D) (p : 0 < D) :
    R*D*L ≤ n^2 := by
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = R*(D^2*L) := by ring
    _ ≤ R*(B*n^2) := Nat.mul_le_mul_left _ h
    _ = R*B*n^2 := (mul_assoc ..).symm
    _ ≤ D*n^2 := Nat.mul_le_mul_right _ d
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem secants (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (k C M b : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ L N : ℕ, 0 < L ∧ ∀ {A : Finset Motion.P} {T : Finset Motion.Line} {p : Marks}
      {n : ℕ} {v : Motion.P → F} {q : F → F → F → Prop},
    N ≤ n → A.card ≤ n → Green69.AtMostOnLine k A → Marked A T p →
    n^2 ≤ C*T.card → small A v M → RC.Net.Bound q b →
    (∀ l ∈ T, q (v (p l 0)) (v (p l 1)) (v (p l 2))) →
    ∃ G : Curve, Irreducible G ∧ G.totalDegree = 3 ∧
      ∃ U ⊆ T, n^2 ≤ L*U.card ∧ ∀ l ∈ U, Contains A G l := by
  obtain ⟨K,hK⟩ := RC.Net.packing F (show 0 ≤ (4:ℝ)*b by positivity)
  let R := 2*(C^2*(2*C))*(k+3)*(M+1)
  let D := R*(3*K^3+1)+2
  have dp : 0 < D := by unfold D;omega
  obtain ⟨L,N,lp,h⟩ := bin_loaded k C ((M+1)*D) kp cp (by positivity)
  refine ⟨L,max N D,lp,?_⟩
  intro A T p n v q big an cap o mass hv hq hh
  have hv' : small A v (M+1) := fun a => (hv a).trans (Nat.le_succ _)
  obtain ⟨u,g,c⟩ := code_of_bound hK (by unfold D;omega : 2 ≤ D)
    ((le_max_right _ _).trans big) an o hv' hq hh
  apply h ((le_max_left _ _).trans big) an cap o mass g
  rw [←mul_assoc (2*(C^2*(2*C))*(k+3))]
  exact compression c (by unfold D;omega : R*(3*K^3+1) ≤ D) dp
end OrchardRoots.Net
end
end
section
namespace OrchardRoots.Spatial.Speed
open Finset Homot Erdos1069 EuclideanGeometry
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma uniform : ∃ K : ℕ, 0 < K ∧ ∀ B : ℕ, 0 < B →
    ∀ n ≥ 2*B, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), s.card = n^2 →
      (richLines s (n/B)).ncard ≤ K*(2*B)^3*n := by
  obtain ⟨C,hc,h⟩ := OMA.SzTrotterSolution
  obtain ⟨K,hK⟩ := exists_nat_gt C
  have kpos : 0 < K := by exact_mod_cast hc.trans hK
  refine ⟨K,kpos,?_⟩
  intro B hb n hn s card
  have two : 2 ≤ n/B := (Nat.le_div_iff_mul_le hb).mpr hn
  have hk : 0 < n/B := by omega
  have le : n ≤ 2*B*(n/B) := by
    have lt := (Nat.div_lt_iff_lt_mul hb).mp (show n/B < n/B+1 by omega)
    nlinarith [Nat.mul_le_mul_left B two]
  have hkn : ((n/B:ℕ):ℝ) ≤ Real.sqrt ((n^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]
    exact_mod_cast Nat.div_le_self n B
  have bound := (le_div_iff₀ (by positivity : 0 < ((n/B:ℕ):ℝ)^3)).mp
    (h _ _ _ card two hkn)
  have aux : (richLines s (n/B)).ncard*(n/B)^3 ≤ K*(n^2)^2 := by
    exact_mod_cast bound.trans (mul_le_mul_of_nonneg_right hK.le (by positivity))
  apply Nat.le_of_mul_le_mul_right (c := (n/B)^3) _ (by positivity)
  calc
    _ ≤ _ := aux
    _ = (K*n)*n^3 := by ring
    _ ≤ (K*n)*(2*B*(n/B))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Estimates (K : ℕ) : Prop :=
  ∀ B : ℕ, 0 < B →
    ∀ n : ℕ, 2*B ≤ n → ∀ Q : Finset Plane, Q.card ≤ n^2 →
      ∃ U : Finset (Finset Plane), U.card ≤ K*(2*B)^3*n ∧
        ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → n ≤ B*(cut Q a b c).card →
          cut Q a b c ∈ U
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inputs : ∃ K : ℕ, 0 < K ∧ Estimates K := by
  obtain ⟨K,hK,u⟩ := uniform
  refine ⟨K,hK,?_⟩
  intro B hb n hn Q qn
  have two : 2 ≤ n/B := (Nat.le_div_iff_mul_le hb).mpr hn
  obtain ⟨s,sub,sz⟩ := Infinite.exists_superset_card_eq (Q.image coord.symm)
    (n^2) (card_image_le.trans qn)
  let F := richLines_finite s two
  let trace := fun L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) => Q.filter fun x => coord.symm x ∈ L
  refine ⟨F.toFinset.image trace,card_image_le.trans ?_,?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ F]
    exact u B hb n hn _ sz
  intro a b c ab big
  have lo : n/B ≤ (cut Q a b c).card := by
    apply Nat.div_le_of_le_mul
    exact big
  obtain ⟨L,isline,eq⟩ := cut_is_line Q a b c ab (two.trans lo)
  refine mem_image.mpr ⟨L,Set.Finite.mem_toFinset _ |>.mpr ?_,eq.symm⟩
  refine ⟨isline,lo.trans ?_⟩
  have inc : (↑((cut Q a b c).image coord.symm) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (s : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [eq] at hy
    obtain ⟨ym,yl⟩ := mem_filter.mp hy
    exact ⟨sub (mem_image_of_mem _ ym),yl⟩
  have u := Set.ncard_le_ncard inc (s.finite_toSet.inter_of_left _)
  simpa only [Set.ncard_coe_finset,card_image_of_injective _ coord.symm.injective] using u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def absolute : ℕ := inputs.choose
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma absolute_pos : 0 < absolute := inputs.choose_spec.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem estimates : Estimates absolute := inputs.choose_spec.2
end
end OrchardRoots.Spatial.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Tag (V : Type*) [AddCommGroup V] [Module ℝ V] (L : ℕ) := V × (Fin L → Homot V)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def word (a : Tag V L) (i : Fin L) := a.2 i * (trans a.1)^i.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def back (a : Tag V L) (z : Fin L × V) := (a.2 z.1)⁻¹.atPoint z.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tests (P Q : Finset V) (a : Tag V L) :=
  (univ ×ˢ Q : Finset (Fin L × V)).filter fun z => back a z ∈ P
variable {a c : Tag V L} {u v : Fin L × V}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma first (e : word a = word c) (d : a ≠ c) : a.1 ≠ c.1 := by
  intro h
  apply d
  refine Prod.ext h (funext fun i => ?_)
  have l := congrFun e i
  unfold word at l
  rw [h] at l
  exact mul_right_cancel l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma move (e : word a = word c) (u : Fin L × V) :
    back c u = back a u + (u.1.val : ℝ) • (c.1-a.1) := by
  have eq := congrArg (fun g : Homot V => g⁻¹.atPoint u.2) (congrFun e u.1)
  simp only [word,mul_inv_rev,trans_pow,trans_inv,mul_at] at eq
  have h : -((u.1.val : ℝ) • a.1) + back a u = -((u.1.val : ℝ) • c.1) + back c u := by
    simpa only [back,atPoint,trans_offset,trans_scale,one_smul] using eq
  rw [smul_sub]
  calc
    _ = (u.1.val : ℝ) • c.1 + (-((u.1.val : ℝ) • c.1) + back c u) := by abel
    _ = _ := by rw [←h]; abel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma unique (e : word a = word c) (d : a ≠ c)
    (g : back a u = back a v) (h : back c u = back c v) : u = v := by
  rw [move e,move e,g] at h
  have l := sub_eq_zero.mpr (add_left_cancel h)
  rw [←sub_smul] at l
  have p := sub_eq_zero.mp ((smul_eq_zero.mp l).resolve_right (sub_ne_zero.mpr (first e d).symm))
  have i : u.1 = v.1 := Fin.ext (Nat.cast_injective (R := ℝ) p)
  unfold back at g
  rw [i] at g
  exact Prod.ext i (at_injective _ g)
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
variable {a c : Tag V L} {u v : Fin L × V} {B : Finset (Tag V L)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma small_overlap (pn : P.card ≤ n) (cap : Capped P k)
    (e : word a = word c) (d : a ≠ c) :
    (tests P Q a ∩ tests P Q c).card ≤ k*n := by
  let B := tests P Q a ∩ tests P Q c
  have h : B.image (back a) ⊆ P :=
    image_subset_iff.mpr fun _ i => (mem_filter.mp (mem_inter.mp i).1).2
  refine (card_le_mul_card_image B (f := back a) k ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card h).trans pn))
  intro p _
  let L₀ := B.filter fun z => back a z = p
  refine cap_image cap L₀ (back c) ?_ ?_ p (c.1-a.1) ?_
  · intro x f y g i
    exact unique e d ((mem_filter.mp f).2.trans (mem_filter.mp g).2.symm) i
  · exact fun _ i => (mem_filter.mp (mem_inter.mp (mem_filter.mp i).1).2).2
  intro z r
  exact ⟨(z.1.val : ℝ),by rw [move e,(mem_filter.mp r).2]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma test_count (o : ∀ i, Rich P Q n C (a.2 i)) :
    L*n ≤ C*(tests P Q a).card := by
  have h : ∀ i : Fin L, n ≤ C*(Q.filter fun q => back a (i,q) ∈ P).card := by
    intro i
    have v := rich_inv (o i)
    unfold Rich hits at v
    unfold back
    exact v
  have r := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum] at r
  refine r.trans (Nat.mul_le_mul_left _ ?_)
  unfold tests
  rw [card_filter,Finset.sum_product]
  simp only [card_filter,le_refl]
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
variable {a c : Tag V L} {u v : Fin L × V} {B : Finset (Tag V L)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma repeated (pn : P.card ≤ n) (qn : Q.card ≤ n) (cap : Capped P k)
    (same : ∀ a ∈ B, ∀ c ∈ B, word a = word c) :
    (∑ a ∈ B, ∑ c ∈ B, (tests P Q a ∩ tests P Q c).card) ≤
      B.card*(L*n+B.card*(k*n)) := by
  have bound (a : Tag V L) (h : a ∈ B) :
      (∑ c ∈ B, (tests P Q a ∩ tests P Q c).card) ≤ L*n+B.card*(k*n) := by
    rw [←add_sum_erase B _ h]
    apply Nat.add_le_add
    · rw [inter_self]
      refine (card_filter_le ..).trans ?_
      rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_left _ qn
    refine (sum_le_sum fun c i => small_overlap (Q := Q) pn cap
      (same a h c (mem_erase.mp i).2) (mem_erase.mp i).1.symm).trans ?_
    rw [sum_const,Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card (erase_subset ..))
  exact (sum_le_sum bound).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma energy (pn : P.card ≤ n) (qn : Q.card ≤ n) (cap : Capped P k)
    (same : ∀ a ∈ B, ∀ c ∈ B, word a = word c)
    (rich : ∀ a ∈ B, ∀ i, Rich P Q n C (a.2 i)) :
    (B.card*(L*n))^2 ≤ C^2*(L*n*(B.card*(L*n+B.card*(k*n)))) := by
  have t := sum_le_sum (s := B) (fun x h => test_count (rich x h))
  rw [sum_const,Nat.nsmul_eq_mul,←mul_sum] at t
  have z := overlap_sq B ((univ : Finset (Fin L)) ×ˢ Q) (tests P Q)
    (fun _ _ => filter_subset ..)
  rw [card_product,card_univ,Fintype.card_fin] at z
  refine (Nat.pow_le_pow_left t 2).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (z.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ qn) (repeated pn qn cap same)))
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
variable {a c : Tag V L} {u v : Fin L × V} {B : Finset (Tag V L)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def length (k C : ℕ) := 2*C^2*k+1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cancel (hn : 0 < n) (pos : 0 < L) (big : 2*C^2*k ≤ L)
    (h : (b*(L*n))^2 ≤ C^2*(L*n*(b*(L*n+b*(k*n))))) : b ≤ 2*C^2 := by
  by_cases z : b = 0
  · rw [z];exact Nat.zero_le _
  have bp : 0 < b := Nat.pos_of_ne_zero z
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < b*L^2*n^2)
  have l := Nat.mul_le_mul_right (b^2*L*n^2) big
  linarith only [h,l]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma short_list (pn : P.card ≤ n) (qn : Q.card ≤ n) (cap : Capped P k) (hn : 0 < n)
    (e : L = length k C) (same : ∀ a ∈ B, ∀ c ∈ B, word a = word c)
    (rich : ∀ a ∈ B, ∀ i, Rich P Q n C (a.2 i)) :
    B.card ≤ 2*C^2 :=
  cancel hn (by rw [e];exact Nat.succ_pos _) (by rw [e];exact Nat.le_succ _)
    (energy pn qn cap same rich)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def data (X : Finset V) (A : Finset (Homot V)) (L : ℕ) :=
  X ×ˢ Fintype.piFinset fun _ : Fin L => A
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma count_words (pn : P.card ≤ n) (qn : Q.card ≤ n) (cap : Capped P k) (hn : 0 < n)
    (e : L = length k C) (X : Finset V)
    (r : ∀ g ∈ A, Rich P Q n C g) :
    X.card*A.card^L ≤ 2*C^2*((data X A L).image word).card := by
  rw [show X.card*A.card^L = (data X A L).card by
    rw [data,card_product,Fintype.card_piFinset_const]]
  apply card_le_mul_card_image
  intro w _
  apply short_list pn qn cap hn e
  · exact fun _ u _ v => (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm
  exact fun _ u i => r _ (Fintype.mem_piFinset.mp (mem_product.mp (mem_filter.mp u).1).2 i)
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
variable {a c : Tag V L} {u v : Fin L × V} {B : Finset (Tag V L)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma word_range (A : Finset (Homot V)) (one : 1 ∈ D) (L : ℕ) :
    ((data (vectors D) A L).image word).card ≤ (A*D^(2*L)).card^L := by
  let W := Fintype.piFinset fun _ : Fin L => A*D^(2*L)
  have sub : (data (vectors D) A L).image word ⊆ W := by
    intro z e
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp e
    obtain ⟨u,v⟩ := mem_product.mp m
    apply Fintype.mem_piFinset.mpr
    intro i
    refine mul_mem_mul (Fintype.mem_piFinset.mp v i) ?_
    have f : D^(2*i.val) ⊆ D^(2*L) :=
      pow_subset_pow (Subset.refl _) one (Nat.mul_le_mul_left _ i.isLt.le)
    apply f
    rw [pow_mul]
    exact pow_mem_pow (mem_vectors.mp u)
  exact (card_le_card sub).trans_eq (by unfold W; rw [Fintype.card_piFinset_const])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few_vectors (pn : P.card ≤ n) (qn : Q.card ≤ n) (cap : Capped P k) (hn : 0 < n)
    (e : L = length k C) (r : ∀ g ∈ A, Rich P Q n C g) (ha : A.Nonempty)
    (small : (A*A⁻¹).card ≤ K*A.card) (kp : 0 < K) :
    (vectors (frequent A (2*K))).card ≤ 2*C^2*(bound K (2*L))^L := by
  let D := frequent A (2*K)
  have one : 1 ∈ D := one_mem_frequent ha (by positivity)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ha.card_pos L)
  refine (count_words pn qn cap hn e _ r).trans ?_
  rw [mul_assoc (2*C^2),←mul_pow]
  exact Nat.mul_le_mul_left _ ((word_range A one L).trans
    (Nat.pow_le_pow_left (right_growth A ha small _) _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cost (k C K : ℕ) :=
  let L := length k C
  2*K*((2*C*k+1)*bound K 6+1)*(2*C^2*(bound K (2*L))^L)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem polynomial (pn : P.card ≤ n) (qn : Q.card ≤ n) (cap : Capped P k)
    (hn : 0 < n) (nc : 2*C ≤ n) (r : ∀ g ∈ A, Rich P Q n C g) (ha : A.Nonempty)
    (small : (A*A⁻¹).card ≤ K*A.card) (kp : 0 < K) :
    A.card ≤ cost k C K := by
  let D := frequent A (2*K)
  have one : 1 ∈ D := one_mem_frequent ha (by positivity)
  have symm : ∀ d ∈ D, d⁻¹ ∈ D := fun _ h => inv_mem_frequent h
  have thin : Thin A⁻¹ (2*C*k+1) := by
    apply rich_thin qn cap hn nc
    intro g hg
    obtain ⟨a,h,rfl⟩ := mem_inv.mp hg
    exact rich_inv (r a h)
  have f := thin_of_small ha thin (right_growth A ha small 6)
  have l := many_translations D one symm f
  have v := few_vectors pn qn cap hn rfl r ha small kp
  refine (card_frequent A ha small).trans ?_
  simp only [cost]
  rw [mul_assoc (2*K)]
  exact Nat.mul_le_mul_left _ (l.trans (Nat.mul_le_mul_left _ v))
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
variable {a c : Tag V L} {u v : Fin L × V} {B : Finset (Tag V L)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def exponent (k C : ℕ) :=
  let L := length k C
  2*(14+(1+4*L)*L)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma scaling (K J m : ℕ) :
    bound (K*J) m = bound K m * J^(1+2*m) := by
  unfold bound
  rw [pow_add,pow_one,pow_mul J,show 2*(K*J)*(K*J) = 2*K*K*J^2 by ring,mul_pow]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma affine (a K J : ℕ) (p : 0 < J) :
    a*bound (K*J) 6 + 1 ≤ (a*bound K 6 + 1)*J^13 := by
  rw [scaling,add_mul,one_mul,mul_assoc,show 1+2*6 = 13 by rfl]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ p) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma price (k C K : ℕ) (p : 0 < J) :
    cost k C (K*J^2) ≤ cost k C K * J^(exponent k C) := by
  let L := length k C
  have h := affine (2*C*k+1) K (J^2) (pow_pos p _)
  have q : (bound (K*J^2) (2*L))^L =
      (bound K (2*L))^L * (J^2)^((1+4*L)*L) := by
    rw [scaling,mul_pow,←pow_mul,show 1+2*(2*L) = 1+4*L by ring]
  change 2*(K*J^2)*_*(2*C^2*(bound (K*J^2) (2*L))^L) ≤
    2*K*_*(2*C^2*(bound K (2*L))^L)*J^(2*(14+(1+4*L)*L))
  rw [q,pow_mul J,pow_add (J^2)]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) ?_
  exact le_of_eq (by ring)
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
variable {a c : Tag V L} {u v : Fin L × V} {B : Finset (Tag V L)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def factor (k C : ℕ) := (4*C*(2*(cutoff C)^2*k))^2+1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sized {a t : ℕ} (mp : 0 < m)
    (ns : n ≤ J*m) (size : m ≤ 4*C*a) (step : m*b ≤ 4*C*t^2)
    (lin : t ≤ 2*(cutoff C)^2*k*n) : b ≤ factor k C*J^2*a := by
  let c := 2*(cutoff C)^2*k
  apply Nat.le_of_mul_le_mul_left _ mp
  calc
    _ ≤ 4*C*t^2 := step
    _ ≤ 4*C*(c*(J*m))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (lin.trans (Nat.mul_le_mul_left _ ns)) _)
    _ = 4*C*c^2*J^2*m*m := by ring
    _ ≤ 4*C*c^2*J^2*m*(4*C*a) := Nat.mul_le_mul_left _ size
    _ = m*((4*C*c)^2*J^2*a) := by ring
    _ ≤ m*(factor k C*J^2*a) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma ratio (pn : P.card ≤ n) (qn : Q.card ≤ n) (cp : Capped P k)
    (cq : Capped Q k) (hc : 0 < C) (hj : 0 < J) (hn : 0 < n)
    (big : 2*cutoff C ≤ n) (ns : n ≤ J*S.card)
    (many : ∀ g ∈ S, Rich P Q n C g) :
    S.card ≤ 4*C*cost k C (factor k C) * J^(exponent k C) := by
  have hs : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le ns))
  have hP : P.Nonempty := by
    obtain ⟨g,hg⟩ := hs
    have s : 0 < C*(hits P Q g).card := hn.trans_le (many g hg)
    exact card_pos.mp ((Nat.pos_of_mul_pos_left s).trans_le (card_filter_le ..))
  let r := fun (g : Homot V) x => g.atPoint x ∈ Q
  have d : ∀ i ∈ S, n ≤ C*(@filter _ (r i) (fun x => Classical.propDecidable _) P).card := by
    intro i hi
    have eq : @filter _ (r i) (fun x => Classical.propDecidable _) P = hits P Q i := by
      unfold hits
      exact congrArg (fun inst => @filter _ (r i) inst P) (Subsingleton.elim _ _)
    rw [eq]
    exact many i hi
  obtain ⟨A,sub,size,paths⟩ := select S P r hc hs hP pn d
  have step := ratios (P:=P) (Q:=Q) (n:=n) (C:=C) S A sub paths
  have lin := linear_bound qn qn cq hn big
    (S := (S*S⁻¹).filter (Rich Q Q n (cutoff C))) (fun _ h => (mem_filter.mp h).2)
  have upper := sized hs.card_pos ns size step lin
  have le : 2*C ≤ n := by
    have h : C ≤ C^2 := by nlinarith
    unfold cutoff at big
    omega
  have f : A.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hs.card_pos.trans_le size))
  have z := polynomial pn qn cp hn le (fun g h => many g (sub h)) f upper
    (by unfold factor; positivity)
  rw [mul_assoc (4*C)]
  exact size.trans (Nat.mul_le_mul_left _ (z.trans (price k C (factor k C) hj)))
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
variable {a c : Tag V L} {u v : Fin L × V} {B : Finset (Tag V L)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def constant (k C : ℕ) := 4*C*cost k C (factor k C) * (1+2*C^2*k)^(exponent k C)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma clear {m n c e B : ℕ} (mp : 0 < m) (a : m ≤ B*n)
    (h : ∀ J : ℕ, 0 < J → n ≤ J*m → m ≤ c*J^e) :
    m^(e+1) ≤ c*(1+B)^e*n^e := by
  let J := n/m+1
  have j : 0 < J := Nat.succ_pos _
  have q : J*m = m*(n/m)+m := by unfold J; rw [add_mul,one_mul,mul_comm (n/m)]
  have l := Nat.mod_add_div n m
  have b := Nat.mod_lt n mp
  have w : n ≤ J*m := by omega
  have x : J*m ≤ (1+B)*n := by rw [add_mul 1 B,one_mul];omega
  calc
    _ = m*m^e := pow_succ' ..
    _ ≤ c*J^e*m^e := Nat.mul_le_mul_right _ (h J j w)
    _ = c*(J*m)^e := by rw [mul_pow,mul_assoc]
    _ ≤ c*((1+B)*n)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x _)
    _ = _ := by rw [mul_pow,mul_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem power (pn : P.card ≤ n) (qn : Q.card ≤ n) (cp : Capped P k)
    (cq : Capped Q k) (hc : 0 < C) (big : 2*cutoff C ≤ n)
    (many : ∀ g ∈ S, Rich P Q n C g) :
    S.card^(exponent k C+1) ≤ constant k C * n^(exponent k C) := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp
  have hn : 0 < n := (show 0 < 2*cutoff C by unfold cutoff;positivity).trans_le big
  have d : 2*C ≤ n := by
    have u : C ≤ C^2 := by nlinarith
    unfold cutoff at big
    omega
  have s := linear_bound pn qn cq hn d many
  exact clear h.card_pos s fun _ a b => ratio pn qn cp cq hc a hn big b many
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem translations (pn : P.card ≤ n) (qn : Q.card ≤ n) (cp : Capped P k)
    (cq : Capped Q k) (hc : 0 < C) (big : 2*cutoff C ≤ n)
    (many : ∀ x ∈ X, n ≤ C*(P.filter fun p => x+p ∈ Q).card) :
    X.card^(exponent k C+1) ≤ constant k C * n^(exponent k C) := by
  have inj : Set.InjOn (fun x : V => trans x) (X : Set V) := fun _ _ _ _ e => congrArg offset e
  rw [←card_image_of_injOn inj]
  refine power pn qn cp cq hc big ?_
  intro g h
  obtain ⟨x,m,rfl⟩ := mem_image.mp h
  simpa only [Rich,hits,atPoint,trans_offset,trans_scale,one_smul] using many x m
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def threshold (k C J : ℕ) :=
  2*cutoff C + J*(4*C*cost k C (factor k C) * J^(exponent k C)) + 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rare (k C J : ℕ) (hc : 0 < C) :
    ∀ n ≥ threshold k C J, ∀ P Q : Finset V, P.card ≤ n → Q.card ≤ n →
      Capped P k → Capped Q k → ∀ S : Finset (Homot V),
      (∀ g ∈ S, Rich P Q n C g) → J*S.card < n := by
  intro n big P Q pn qn cp cq S rich
  unfold threshold at big
  have hn : 0 < n := by omega
  by_contra! h
  have hj : 0 < J := Nat.pos_of_mul_pos_right (hn.trans_le h)
  have m := ratio pn qn cp cq hc hj hn (by omega) h rich
  have l := h.trans (Nat.mul_le_mul_left _ m)
  omega
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Homot.Speed
open Finset Products Overlap
open scoped Classical Pointwise
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P Q X : Finset V} {A D S : Finset (Homot V)}
  {k n C K L J m b : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def incidenceLimit (k B C : ℕ) := threshold k (2*C*(B+1)) (2*C) + 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem incidences (k B C : ℕ) (hc : 0 < C) :
    ∀ n ≥ incidenceLimit k B C, ∀ P Q : Finset V, P.card ≤ n → Q.card ≤ n →
      Capped P k → Capped Q k → ∀ S : Finset (Homot V), S.card ≤ B*n →
      C * (∑ g ∈ S, (hits P Q g).card) < n^2 := by
  let F := 2*C*(B+1)
  let N := threshold k F (2*C)
  have hN := rare (V:=V) k F (2*C) (by unfold F; positivity)
  intro n hn P Q pn qn cp cq S sn
  change N+1 ≤ n at hn
  let A := S.filter (Rich P Q n F)
  have small : 2*C*A.card < n :=
    hN n (by omega) P Q pn qn cp cq A (fun _ h => (mem_filter.mp h).2)
  have bounded : F*(∑ g ∈ S, (hits P Q g).card) ≤ S.card*n + A.card*(F*n) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ g ∈ S, (n + if Rich P Q n F g then F*n else 0) := by
        apply sum_le_sum
        intro g _
        split
        · exact le_add_left (Nat.mul_le_mul_left _ ((card_filter_le ..).trans pn))
        · rename_i h
          rw [add_zero]
          exact (lt_of_not_ge h).le
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [A]
  have pos : 0 < n := by omega
  have dbl : 2*C*(∑ g ∈ S, (hits P Q g).card) < 2*n^2 := by
    apply lt_of_mul_lt_mul_left (a := B+1) _ (by positivity)
    calc
      _ = F*(∑ g ∈ S, (hits P Q g).card) := by unfold F; ring
      _ ≤ _ := bounded
      _ ≤ B*n*n + A.card*(F*n) := Nat.add_le_add_right (Nat.mul_le_mul_right _ sn) _
      _ = B*n*n + (2*C*A.card)*((B+1)*n) := by unfold F; ring
      _ < B*n*n + n*((B+1)*n) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right small (by positivity)) _
      _ ≤ _ := by nlinarith [sq_nonneg (n:ℤ)]
  rw [mul_assoc] at dbl
  exact lt_of_mul_lt_mul_left dbl (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def listLimit (k B M C : ℕ) := incidenceLimit k B (C^2*M) + 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lists {I Z : Type*} [DecidableEq Z] (k B M C : ℕ) (hm : 0 < M) (hc : 0 < C) :
    ∀ n ≥ listLimit k B M C, ∀ (P : Finset V) (S : Finset I) (U : Finset Z) (p : I → Finset Z),
      P.card ≤ n → Capped P k → S.card ≤ n^2 → U.card ≤ M*n^2 →
      (∀ i ∈ S, p i ⊆ U) →
      (∀ i ∈ S, ∃ (T : Finset I) (g : I → Homot V), T.card ≤ B*n ∧ Set.InjOn g (↑T) ∧
        ∀ j ∈ S, (p i ∩ p j).Nonempty → j ∈ T ∧
          (p i ∩ p j).card ≤ (hits P P (g j)).card) →
      C * (∑ i ∈ S, (p i).card) < n^3 := by
  let N := incidenceLimit k B (C^2*M)
  have hN := incidences (V := V) k B (C^2*M) (by positivity)
  intro n hn P S U p pn cap sn un sub geom
  change N+1 ≤ n at hn
  have pos : 0 < n := by omega
  let w := fun i j => (p i ∩ p j).card
  have row (i : I) (hi : i ∈ S) : C^2*M*(∑ j ∈ S, w i j) < n^2 := by
    obtain ⟨T,g,tb,inj,h⟩ := geom i hi
    have hit := hN n (by omega) P P pn pn cap cap (T.image g) (card_image_le.trans tb)
    rw [sum_image inj] at hit
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hit
    have le : (∑ j ∈ S, w i j) = ∑ j ∈ S.filter (fun j => (p i ∩ p j).Nonempty), w i j := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split
      · rfl
      · rename_i hj
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hj)
    rw [le]
    refine le_trans (sum_le_sum (g := fun j => (hits P P (g j)).card)
      (fun j hj => (h j (mem_filter.mp hj).1 (mem_filter.mp hj).2).2)) ?_
    exact sum_le_sum_of_subset (fun j hj => (h j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1)
  have all : C^2*M*(∑ i ∈ S, ∑ j ∈ S, w i j) < n^4 := by
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]; positivity
    rw [mul_sum]
    calc
      _ < ∑ _ ∈ S, n^2 := sum_lt_sum_of_nonempty ne row
      _ = S.card*n^2 := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ sn
      _ = _ := by ring
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ = C^2*(∑ i ∈ S, (p i).card)^2 := mul_pow ..
    _ ≤ C^2*((M*n^2)*(∑ i ∈ S, ∑ j ∈ S, w i j)) :=
      Nat.mul_le_mul_left _ ((overlap_sq S U p sub).trans (Nat.mul_le_mul_right _ un))
    _ = n^2*(C^2*M*(∑ i ∈ S, ∑ j ∈ S, w i j)) := by ring
    _ < n^2*n^4 := Nat.mul_lt_mul_of_pos_left all (by positivity)
    _ = _ := by ring
end
end OrchardRoots.Homot.Speed
end
section
namespace OrchardRoots.Spatial.Speed
open Finset Homot Homot.Speed
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def budget (k B : ℕ) := absolute*(2*B)^3*2*k
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma budget_pos {k B : ℕ} (hk : 0 < k) (hb : 0 < B) : 0 < budget k B := by
  have := absolute_pos
  unfold budget
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem keys (k B : ℕ) (hb : 0 < B) :
    ∀ n ≥ 2*B, ∀ D : Finset Plane, D.card ≤ n → Capped D k →
      ∃ U : Finset Key, U.card ≤ budget k B*n^2 ∧
        ∀ (p q : Space), p ≠ q → n ≤ B*(pencil D p q).card →
          ∀ d ∈ D, ∀ e ∈ D, d.1 ≠ e.1 → sec d e ∈ pencil D p q →
            (pencil D p q,d,e) ∈ U := by
  let L := absolute*(2*B)^3
  have thm := estimates B hb
  unfold budget
  intro n hn D dn cap
  have qn : (secants D).card ≤ n^2 :=
    card_image_le.trans (by rw [card_product,sq]; exact Nat.mul_le_mul dn dn)
  obtain ⟨Z,sz,cov⟩ := thm n hn (secants D) qn
  let U := Z.filter fun u => ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ u = cut (secants D) a b c
  refine ⟨codes D U,?_,?_⟩
  · refine (codes_bound cap (U := U) (fun _ h => (mem_filter.mp h).2)).trans ?_
    have su : U.card ≤ L*n := (card_filter_le ..).trans sz
    exact (Nat.mul_le_mul su (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 dn))).trans_eq
      (by ring)
  intro p q pq big d hd e he ne h
  have m := has_normal pq (show (pencil D p q).Nonempty from ⟨_,h⟩)
  refine mem_biUnion.mpr ⟨pencil D p q,mem_filter.mpr ⟨cov _ _ _ m big,
    ⟨_,_,_,m,rfl⟩⟩,mem_image.mpr ⟨(d,e),mem_filter.mpr
    ⟨mem_product.mpr ⟨hd,he⟩,ne,h⟩,rfl⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def activeLimit (k B C : ℕ) := max (listLimit k k (budget k B) (C*k)) (2*B)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem activeBound (k B C : ℕ) (hk : 0 < k) (hb : 0 < B) (hc : 0 < C) :
    ∀ n ≥ activeLimit k B C, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → separated D →
      C*(∑ x ∈ P ×ˢ R, (options D n B P x).card) < n^3 := by
  let M := budget k B
  have hm := budget_pos hk hb
  have cov := keys k B hb
  have hN := lists (V:=Space) (I:=Base) (Z:=Key) k k M (C*k) hm (by positivity)
  intro n hn P R D pn rn dn cp cr cd sep
  unfold activeLimit at hn
  have large := (le_max_right ..).trans hn
  obtain ⟨U,um,big⟩ := cov n large D dn cd
  have inside : ∀ x ∈ P ×ˢ R, labels D n B P x ⊆ U := by
    intro x _ t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have h := (mem_filter.mp hq).2
    have ne : x.1 ≠ q := fun e => h.2.2.1 (by rw [e])
    exact big x.1 q ne h.2.2.2 _ h.1.2 _ h.2.1.2
      (fun e => h.2.2.1 (sep h.1.2 h.2.1.2 e))
      (sec_pencil sep h.1 h.2.1 h.2.2.1)
  have sn : (P ×ˢ R).card ≤ n^2 := by rw [card_product,sq]; exact Nat.mul_le_mul pn rn
  have bound := hN n ((le_max_left ..).trans hn) P (P ×ˢ R) U (labels D n B P)
    pn cp sn um inside (fun x _ => ⟨peers P R D x,move x,
      (peers_bound P R cr D x).trans (Nat.mul_le_mul_left k pn),match_inj P R D x,
      fun y hy h => ⟨matching x y hy h,overlap sep hb large x y⟩⟩)
  refine lt_of_le_of_lt ?_ bound
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  exact sum_le_sum fun x _ => options_bound cp n B x
end
end OrchardRoots.Spatial.Speed
end
section
namespace OrchardRoots.Spatial.Speed
open Finset Homot Homot.Speed
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sepLimit (k C : ℕ) :=
  max (activeLimit k (4*C^2*k^2) (2*C^2)) (4*C^2*(k+1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fewSep (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∀ n ≥ sepLimit k C, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → separated D →
      C*(edges P R D).card < n^2 := by
  let B := 4*C^2*k^2
  have hb : 0 < B := by unfold B; positivity
  have lim := activeBound k B (2*C^2) hk hb (by positivity)
  intro n hn P R D pn rn dn cp cr cd sep
  unfold sepLimit at hn
  have large := (le_max_right ..).trans hn
  have pos : 0 < n := lt_of_lt_of_le (by positivity) large
  have few := lim n ((le_max_left ..).trans hn) P R D pn rn dn cp cr cd sep
  exact combine pos hb le_rfl large ((energy P R D).trans (Nat.mul_le_mul_right _ rn))
    (common_bound cr cd sep pn rn) few
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def limit (k C : ℕ) := sepLimit k (C*k)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem directions (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∀ n ≥ limit k C, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → C * (edges P R D).card < n^2 := by
  have h := fewSep k (C*k) hk (by positivity)
  intro n hn P R D pn rn dn cp cr cd
  obtain ⟨E,sub,sep,bound⟩ := reduce_vertical P R cd
  have ce : Capped E k := fun T ht => cd T (Subset.trans ht sub)
  have s := h n hn P R E pn rn ((card_le_card sub).trans dn) cp cr ce sep
  rw [mul_assoc] at s
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) s
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem triples (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∀ n ≥ limit k C, ∀ A : Finset Plane, A.card ≤ n → Capped A k →
      ∀ s t : Plane → ℝ, (∀ x ∈ A, s x ≠ 0) → (∀ x ∈ A, t x ≠ 0) →
      C*(agreements A s t).card < n^2 := by
  have hN := directions k C hk hc
  intro n hn A an cap s t ns nt
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (agreement_bound ns nt))
    (hN n hn _ _ _ (card_image_le.trans an) (card_image_le.trans an) an
      (lift_cap hk cap ns) (lift_cap hk cap nt) cap)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rectangles (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∀ n ≥ limit k C + 1, ∀ A : Finset Plane, A.card ≤ n → Capped A k →
      ∀ r : Plane → Plane → ℝ, (∀ x ∈ A, ∀ z ∈ A, r x z ≠ 0) →
      C*(∑ x ∈ A ×ˢ A, (balanced A r x.1 x.2).card) < n^4 := by
  have hN := triples k C hk hc
  intro n hn A an cap r nz
  have pos : 0 < n := by omega
  rcases A.eq_empty_or_nonempty with e|ne
  · simp [e]; positivity
  rw [mul_sum]
  calc
    _ < ∑ _ ∈ A ×ˢ A, n^2 := by
      apply sum_lt_sum_of_nonempty (ne.product ne)
      intro x hx
      obtain ⟨ha,hb⟩ := mem_product.mp hx
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card (balanced_subset nz hb)))
        (hN n (by omega) A an cap _ _ (fun y hy => div_ne_zero (nz _ ha _ hb) (nz _ hy _ hb))
          (nz _ ha))
    _ = A.card*A.card*n^2 := by rw [sum_const,card_product,Nat.nsmul_eq_mul]
    _ ≤ n*n*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul an an)
    _ = _ := by ring
end
end OrchardRoots.Spatial.Speed
end
section
namespace OrchardRoots.Spatial.Shadow
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem difference {x y z : Plane} {a b c s t u v : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0)
    (h₀ : c = u*a+v*b)
    (h₁ : c • z = u • a • x + v • b • y)
    (h₂ : t = u*s) :
    (a / s) • (x-y) = (c / t) • (z-y) := by
  have hh : c • (z-y) = (u*a) • (x-y) := by
    rw [smul_sub,h₁,← mul_smul,← mul_smul,h₀,add_smul]
    module
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,hh,← mul_smul,← mul_smul]
  congr 1
  field_simp
  rw [h₂]
  ring
variable {I L : Type*} {k C n : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def factor (p : L → Plane) (w f : L → ℝ) (x : Plane) : ℝ :=
  if h : ∃ i, p i = x ∧ f i ≠ 0 then w h.choose / f h.choose else 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem factor_ne {p : L → Plane} {w f : L → ℝ} (hw : ∀ i, w i ≠ 0) (x : Plane) :
    factor p w f x ≠ 0 := by
  unfold factor
  split
  · rename_i h
    exact div_ne_zero (hw _) h.choose_spec.2
  exact one_ne_zero
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem factor_apply {p : L → Plane} {w f : L → ℝ} {l : L}
    (hp : Function.Injective p) (hf : f l ≠ 0) :
    factor p w f (p l) = w l / f l := by
  let h : ∃ i, p i = p l ∧ f i ≠ 0 := ⟨l,rfl,hf⟩
  rw [factor,dif_pos h,hp h.choose_spec.1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem few {T : Finset I} {A : Finset Plane} {x y z : I → L}
    {p : L → Plane} {w f : L → ℝ}
    (hk : 0 < k) (hC : 0 < C) (hn : Speed.limit k C ≤ n)
    (ha : A.card ≤ n) (hc : Capped A k)
    (hp : Function.Injective p) (hA : ∀ i, p i ∈ A) (hw : ∀ i, w i ≠ 0)
    (hi : Set.InjOn (fun e => (x e,z e)) ↑T)
    (h : ∀ e ∈ T, x e ≠ z e ∧ f (x e) ≠ 0 ∧ f (z e) ≠ 0 ∧ f (y e) = 0 ∧
      ∃ u v : ℝ, w (z e) = u*w (x e)+v*w (y e) ∧
        w (z e) • p (z e) = u • w (x e) • p (x e) + v • w (y e) • p (y e) ∧
        f (z e) = u*f (x e) + v*f (y e)) :
    C*T.card < n^2 := by
  let g := factor p w f
  have nz : ∀ x ∈ A, g x ≠ 0 := fun _ _ => factor_ne hw _
  apply lt_of_le_of_lt _ (Speed.triples k C hk hC n hn A ha hc g g nz nz)
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun e => (p (x e),p (z e)))
  · intro e he
    obtain ⟨ne,hx,hz,hy,u,v,h₀,h₁,h₂⟩ := h e he
    rw [hy,mul_zero,add_zero] at h₂
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hA _,hA _⟩,hp.ne ne,p (y e),hA _,?_⟩
    change factor p w f (p (x e)) • _ = factor p w f (p (z e)) • _
    rw [factor_apply hp hx,factor_apply hp hz]
    exact difference hx hz h₀ h₁ h₂
  intro i h₁ j h₂ he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  exact hi h₁ h₂ (Prod.ext (hp ha) (hp hb))
end
end OrchardRoots.Spatial.Shadow
end
section
namespace OrchardRoots.Spatial.Shadow
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem recenter {V : Type*} [AddCommGroup V] [Module ℝ V] {J : Type*}
    {s : J → ℝ} {p : J → V} {x y : V}
    (h : ∀ r, p r = (1-s r) • x + s r • y)
    (a b c : J) (hne : s a ≠ s b) :
    p c = (1-(s c-s a)/(s b-s a)) • p a + ((s c-s a)/(s b-s a)) • p b := by
  let t := (s c-s a)/(s b-s a)
  have e : t * (s b-s a) = s c-s a := div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
  have h₁ : (1-t)*(1-s a)+t*(1-s b) = 1-s c := by linarith
  have h₂ : (1-t)*s a+t*s b = s c := by linarith
  change p c = (1-t) • p a + t • p b
  rw [h c,h a,h b,smul_add,smul_add,← mul_smul,← mul_smul,← mul_smul,← mul_smul]
  rw [add_add_add_comm,← add_smul,← add_smul,h₁,h₂]
variable {I L J : Type*} {k C n : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exceptional {A : Finset Plane} {p : L → Plane} {w f : L → ℝ}
    {T : Finset I} {r : I → J → L} {s : I → J → ℝ}
    {a b c d e : J}
    (hk : 0 < k) (hC : 0 < C) (hn : Speed.limit k C ≤ n)
    (ha : A.card ≤ n) (hc : Capped A k) (hp : Function.Injective p)
    (hA : ∀ i, p i ∈ A) (hw : ∀ i, w i ≠ 0)
    (hi : Set.InjOn (fun i => (r i a,r i c)) ↑T)
    (hab : a ≠ b) (hac : a ≠ c) (hcb : c ≠ b)
    (hs : ∀ i ∈ T, Function.Injective (s i))
    (hr : ∀ i ∈ T, Function.Injective (r i))
    (h₁ : ∀ i ∈ T, ∀ j, w (r i j) = (1-s i j)*w (r i d) + s i j*w (r i e))
    (h₂ : ∀ i ∈ T, ∀ j, w (r i j) • p (r i j) =
      (1-s i j) • w (r i d) • p (r i d) + s i j • w (r i e) • p (r i e))
    (h₃ : ∀ i ∈ T, ∀ j, f (r i j) = (1-s i j)*f (r i d) + s i j*f (r i e))
    (h₄ : ∀ i ∈ T, ∀ j, f (r i j) = 0 ↔ j = b) :
    C*T.card < n^2 := by
  apply few (f := f) (x := fun i => r i a) (y := fun i => r i b)
    (z := fun i => r i c) hk hC hn ha hc hp hA hw hi
  intro i h
  have hn' := (hs i h).ne hab
  let t := (s i c-s i a)/(s i b-s i a)
  refine ⟨(hr i h).ne hac,mt (h₄ i h a).mp hab,mt (h₄ i h c).mp hcb,
    (h₄ i h b).mpr rfl,1-t,t,?_,?_,?_⟩
  · exact recenter (s := s i) (p := w ∘ r i)
      (x := w (r i d)) (y := w (r i e)) (h₁ i h) a b c hn'
  · exact recenter (s := s i) (p := fun j => w (r i j) • p (r i j))
      (x := w (r i d) • p (r i d)) (y := w (r i e) • p (r i e)) (h₂ i h) a b c hn'
  exact recenter (s := s i) (p := f ∘ r i)
    (x := f (r i d)) (y := f (r i e)) (h₃ i h) a b c hn'
end
end OrchardRoots.Spatial.Shadow
end
section
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def xy : (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (v 0,v 1)
  invFun v := WithLp.toLp 2 ![v.1,v.2]
  left_inv _ := Plane.point_eq rfl rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma image_collinear {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] [DecidableEq Y] {P : Finset X} (f : X ≃ₗ[ℝ] Y)
    (h : Collinear ℝ (P : Set X)) : Collinear ℝ (↑(P.image f) : Set Y) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨a,v,hv⟩ := h
  refine ⟨f a,f v,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht⟩ := hv y hy
  refine ⟨t,?_⟩
  rw [ht,vadd_eq_add,vadd_eq_add,map_add,map_smul]
open OrchardTriple.Count
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 230000 in
theorem bound_of_cap {P : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (h : Green69.AtMostOnLine k (P.image xy)) :
    maxCollinear P ≤ k := by
  obtain ⟨L,hL,u⟩ := (le_maxCollinear_iff P _).mp (le_refl _)
  let T := P.filter (· ∈ L)
  have s : T ⊆ P := filter_subset ..
  have col : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) :=
    (Plane.collinear hL).subset (fun _ hx => (mem_filter.mp hx).2)
  have a := h _ (image_mono xy s) (image_collinear xy col)
  rw [card_image_of_injective _ xy.injective] at a
  exact u.trans a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 230000 in
theorem cap_of_bound {P : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ} (h : maxCollinear P ≤ k) :
    Green69.AtMostOnLine (k+1) (P.image xy) := by
  intro S sub hc
  let T := S.image xy.symm
  have tcard : T.card = S.card := card_image_of_injective _ xy.symm.injective
  rw [←tcard]
  have col : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := image_collinear xy.symm hc
  have st : T ⊆ P := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (sub hu)
    rwa [LinearEquiv.symm_apply_apply]
  rcases le_or_gt T.card 1 with lt|lt
  · omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp lt
  have hi : T.card ≤ pointsOn P line[ℝ,a,b] := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨st hx,col.mem_affineSpan_of_mem_of_ne ha hb hx ne⟩
  exact ((le_maxCollinear_iff P T.card).mpr ⟨_,Plane.isLine_join ne,hi⟩).trans
    (h.trans (Nat.le_succ _))
end OrchardTriple
end
end
section
open Finset EuclideanGeometry Filter
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Infinity
open OrchardTriple.Homogeneous OrchardRoots.Spatial
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sides (b : Fin 3) : ∃ a c : Fin 3, a ≠ b ∧ a ≠ c ∧ c ≠ b := by
  fin_cases b
  · exact ⟨1,2,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨0,1,by decide⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem one_role (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Site Label : Type*} [Fintype Label] (E : Finset Site)
      (A : Site → Fin 3 → Label) (m : Label → ℝ) (R : Label → V)
      (y : Label → ℝ) (w : Fin 3), Fintype.card Label ≤ n →
      Model A m k R → (∀ e, Function.Injective (m ∘ A e)) → y ∈ redrawings A m →
      (∀ e ∈ E, Exactly A y w e) → (E.card:ℝ) < δ*(n:ℝ)^2 := by
  obtain ⟨C,hC⟩ := exists_nat_gt δ⁻¹
  have c : (0:ℝ) < C := (inv_pos.mpr hd).trans hC
  have cp := Nat.cast_pos.mp c
  filter_upwards [eventually_ge_atTop (Speed.limit (k+1) C)] with n hn
  intro Site Label _ E A m R y w hc hR ht hy he
  obtain ⟨P,hP,hp⟩ := hR.bound
  obtain ⟨a,b,ha,hb,hw⟩ := sides w
  let f := fun i => xy (point (R i))
  let X := Finset.univ.image f
  have cap : OrchardRoots.Capped X (k+1) := by
    have inc : X ⊆ P.image xy := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem xy (hp i)
    exact fun T h => OrchardRoots.Motion.capped_of_green (cap_of_bound hP) T (h.trans inc)
  have px : X.card ≤ n := card_image_le.trans (by rwa [card_univ])
  have inj : Function.Injective f := xy.injective.comp hR.faithful
  have label (l) : f l ∈ X := mem_image_of_mem _ (mem_univ _)
  have t (e : Site) (_ : e ∈ E) : Function.Injective (weight A m e) := by
    intro i j h
    have ne := sub_ne_zero.mpr ((ht e).ne (by decide : (1 : Fin 3) ≠ 0))
    exact ht e (sub_left_inj.mp ((div_left_inj' ne).mp h))
  have eq (l) : (R l).1 • f l = xy (R l).2 := by
    rw [show f l = xy (point (R l)) from rfl,point,←map_smul,smul_inv_smul₀ (hR.regular l)]
  have few : C*E.card < n^2 := by
    refine Shadow.exceptional (A := X) (p := f) (r := A) (s := weight A m)
      (a := a) (b := w) (c := b) (d := 0) (e := 1) (f := y)
      (Nat.succ_pos _) cp hn px cap inj label hR.regular
      (hR.pairs a b hb).injOn ha hb hw t (fun i _ => (ht i).of_comp) ?_ ?_ ?_ ?_
    · intro i _ j
      exact congrArg Prod.fst (hR.linear i j)
    · intro i _ j
      rw [eq,eq,eq,hR.linear i j,Prod.snd_add,map_add]
      exact congrArg₂ (· + ·) (xy.map_smul _ (R (A i 0)).2) (xy.map_smul _ (R (A i 1)).2)
    · intro i _ j
      rw [weight_eq ht hy i j]
      ring
    intro i hi j
    constructor
    · exact fun e => Classical.byContradiction fun h => (he i hi).2 j h e
    rintro rfl
    exact (he i hi).1
  apply lt_of_mul_lt_mul_left _ c.le
  have g : (C:ℝ)*E.card < (n:ℝ)^2 := by exact_mod_cast few
  rw [←mul_assoc]
  exact g.trans_le (le_mul_of_one_le_left (sq_nonneg _) ((inv_lt_iff_one_lt_mul₀ hd).mp hC).le)
end OrchardTriple.FiniteRank.Infinity
end
end
section
section TripleSetting
open Finset Filter EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Sweep Rooted
variable {L a δ : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Setting (S : Patches L a δ) (k : ℕ) : Prop where
  planar : S.Real k
  closed : ∀ {D : S.Data} {G : Schedule D.tests} {B : Rooted S} {d : ℕ}
    {v : B.Decoration d}, ListData G B v → ∀ P : B.Physical D,
      Slope.SpanClosed (liveRole P) (vec D v) 3
end OrchardTriple.FiniteRank
end
end TripleSetting
section SourceRegular
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem injective_role (P : B.Physical D) (p : B.Node) :
    Function.Injective (B.slope ∘ B.atRole p) := by
  intro i j he
  by_contra hn
  exact (sub_ne_zero.mpr (show B.slope (B.atRole p i) ≠ B.slope (B.atRole p j) from
    sub_ne_zero.mp (abs_pos.mp ((S.patch 0).pos.trans_le (P.blowup.transverse p p hn)))))
      (sub_eq_zero.mpr he)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem live_frame (hS : Setting S k) (P : B.Physical D) (Z : B.Routing) (h : ListData G B v) :
    Slope.Frame (liveRole P) (slope B D) (vec D v) 2 := by
  refine ⟨le_rfl, ?_, (fun e => injective_role P e.val), ?_, ?_, hS.closed h P⟩
  · intro l
    obtain ⟨p,hp,he⟩ := Z.exists_chosen P.good l.property
    exact ⟨⟨p,hp⟩,_,Subtype.ext he⟩
  · intro j
    rw [redraw_iff]
    exact fun p => h.redraws p.val p.property j
  obtain ⟨j,hj⟩ := h.slope
  have he : slope B D = fun l => vec D v l j := funext fun l => (hj l.val l.property).symm
  rw [he]
  exact evalOn_coord _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_frame (hS : Setting S k) (h : ListData G B v) (hw : A.Suitable w)
    (hs : stableOn (vec D v) (A.window w) (w.height P)) :
    Slope.Frame (A.role w) (A.m w) (A.feat w v) 2 := by
  have closed : Slope.SpanClosed (A.role w) (A.feat w v) 3 := by
    intro p hp hz e t
    let F (l : Live B D) := MvPolynomial.eval (vec D v l) p
    have hF : F ∈ evalOn (vec D v) 4 := mem_evalOn.mpr ⟨p,hp.trans (by decide),rfl⟩
    have zero : F = 0 := by
      refine (hs F 0 0 hF (Submodule.zero_mem _) (Submodule.zero_mem _) ?_).1
      intro i hi
      simp only [Pi.zero_apply,mul_zero,add_zero]
      exact hz ⟨i.val,A.mem_window.mp hi⟩
    exact hS.closed h P p hp (fun l => congrFun zero l) ⟨e.val,(A.mem_marks.mp e.property).2.1⟩ t
  refine ⟨le_rfl,A.used hw,(fun e => injective_role P e.val),
    A.finite_redraw _ h.redraws, ?_, closed⟩
  obtain ⟨j,hj⟩ := h.slope
  have he : A.m w = fun l => A.feat w v l j :=
    funext fun l => (hj l.val (A.live l.property)).symm
  rw [he]
  exact evalOn_coord _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem represented (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (Z : B.Routing) (hv : P.Generic v) (hs : B.Spans D v) (hr : B.Redraws D v)
    (hf : Slope.Frame (liveRole P) (slope B D) (vec D v) 2)
    (hJ : aperture P.A 4 ≤ J) (hN : J+1 ≤ A.K) (hrep : B.Reproduces D v)
    (hw : ∀ᶠ n in U, A.Suitable (rootView ν n)) :
    ∀ᶠ n in U, ¬ A.Fails (rootView ν n) v := by
  apply Ultrafilter.eventually_not.mpr
  intro hn
  obtain ⟨ε,he,k,hk,Q,hq⟩ := A.sequence (fun _ => rfl) hr hw hn
  let K := aperture P.A 1
  obtain ⟨C,hC,θ,hθ,hfit⟩ := A.fit s Z hN hq hrep K
  apply A.nonzero s u Z hv hs hr he hq hJ hN le_rfl hC hθ hfit
  apply A.first_vanish s Z (fun _ => rfl) hv hs hf (by simp at hk; omega) hq
  intro g hg hz p
  have hh := flag_mass s u hv (hJ.trans ((Nat.le_succ J).trans hN))
    (le_refl K) hN
  have hl := hh.to_zero hJ (A.moment_approx u hv le_rfl hC hθ hq hfit hg hz p)
  have ht := hl.congr (A.large_moment ν Q g p)
  simpa only [sub_add_cancel,zero_add] using (A.moment_flags s Z hv hq hg p).add ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Rigid (w : View) (v : B.Decoration d) : Prop where
  good : A.Suitable w
  frame : Slope.Frame (A.role w) (A.m w) (A.feat w v) 2
  affine : GeneratedOne (A.role w) (A.X w) (A.m w) (A.h w)
  constant : Slope.ConstantRepresented (A.role w) (A.m w) (A.h w) (A.feat w v) 2
  stable : stableOn (vec D v) (A.window w) (w.height P)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem stable_window {Y : ℕ → View} (s : Survey P G U Y) (Z : B.Routing) (hv : P.Generic v) :
    ∀ᶠ i in U, stableOn (vec D v) (A.window (Y i)) ((Y i).height P) := by
  apply stable
  intro l t ht ε he
  filter_upwards [A.approach s Z hv l.property ht he] with i hi
  obtain ⟨k,hk,h₁,h₂⟩ := hi
  rw [Prod.dist_eq] at h₁
  exact ⟨⟨k,A.live hk⟩,A.mem_window.mpr hk,(max_lt_iff.mp h₁).1,h₂⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem product (h : stableOn (vec D v) (A.window w) (w.height P)) :
    Slope.ProductSupport (A.feat w v) (A.h w) := by
  intro f g k hf hg hk hz
  obtain ⟨p,hp,rfl⟩ := mem_evalOn.mp hf
  obtain ⟨q,hq,rfl⟩ := mem_evalOn.mp hg
  obtain ⟨r,hr,rfl⟩ := mem_evalOn.mp hk
  let F (a : MvPolynomial (Fin d) ℝ) (i : Live B D) := MvPolynomial.eval (vec D v i) a
  obtain ⟨h₁,h₂,h₃⟩ := h (F p) (F q) (F r) (mem_evalOn.mpr ⟨p,hp,rfl⟩)
    (mem_evalOn.mpr ⟨q,hq,rfl⟩) (mem_evalOn.mpr ⟨r,hr,rfl⟩)
    (fun i hi => hz ⟨i.val,A.mem_window.mp hi⟩)
  let pick (i : A.keep w) : Live B D := ⟨i.val,A.live i.property⟩
  exact ⟨funext fun i => congrFun h₁ (pick i),funext fun i => congrFun h₂ (pick i),
    funext fun i => congrFun h₃ (pick i)⟩
end Cut
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Regular (A : Cut P G) (v : B.Decoration d) (ν : ℕ → ℕ) : Prop where
  list : ListData G B v
  reproduce : B.Reproduces D v
  localAcc : LocalAccuracy P
  survey : Survey P G atTop (rootView ν)
  rigid : ∀ᶠ n in U, A.Rigid (rootView ν n) v
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem regular_of_list (hS : Setting S k) (h : ListData G B v) (hrep : B.Reproduces D v) :
    ∃ (P : B.Physical D) (A : Cut P G) (ν : ℕ → ℕ), Regular A v ν := by
  obtain ⟨P,hg,_,ha⟩ := h.root.rich.physical h.root.trace
  have ht : LocalAccuracy P := fun K J => ha J K
  have hv := P.measured h.measured
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨ν,hν⟩ := global_views h.root.rich hg
  have s : Survey P G U (rootView ν) := hν.mono U_le
  let J := aperture P.A 4
  let N := max (reachDisk P.A) (J+1)
  obtain ⟨η,u⟩ := moving_views h.root.rich hg ht J
  obtain ⟨A,hA,hw⟩ := s.good_windows Z (fun _ => rfl) N (le_max_left _ _)
  have hN : J+1 ≤ A.K := hA.symm ▸ le_max_right _ _
  have hn := A.represented s (η := η) u Z hv h.spans h.redraws (Cut.live_frame hS P Z h)
    (le_refl J) hN hrep hw
  refine ⟨P,A,ν,h,hrep,ht,hν,?_⟩
  filter_upwards [hw,hn,A.stable_window s Z hv] with n hw' hn' ht'
  have hf := A.finite_frame hS h hw' ht'
  exact ⟨hw',hf,hf.generate_one (A.incident _) (Classical.byContradiction fun he => hn' (.inl he)),
    Classical.byContradiction (fun he => hn' (.inr he)),ht'⟩
end OrchardTriple.FiniteRank.Sweep
end
end SourceRegular
section TripleModels
open Finset Filter EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open OrchardTriple.Homogeneous Arrays Sweep Rooted
variable {k : ℕ} {a L δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Setting.models (hS : Setting S k) (g : Regular T v ν) :
    ∀ᶠ n in U, let w := rootView ν n
      ∃ R : ↥(T.keep w) → V, Model (T.role w) (T.m w) k R := by
  let s := g.survey.mono U_le
  filter_upwards [g.rigid,s.scale] with n hn hs
  exact (T.blowup _ hs s.geo.origin_zero).model hS.planar hn.frame.used (T.incident _)
    hn.affine hn.frame.transverse
end OrchardTriple.FiniteRank
end
end TripleModels
end
section
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ} {ν : ℕ → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def SecantSparse (S : Patches L a δ) : Prop :=
  ∀ {D : S.Data} {G : Schedule D.tests} {B : Rooted S} {P : B.Physical D}
    (A : Cut P G) (ν : ℕ → ℕ) (d b M C : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ n in U, let w := rootView ν n
      ∀ (W : Finset (A.marks w)) (I : Finset (A.keep w))
        (g : A.keep w → RC.Net.Pad (Fin d))
        (q : RC.Net.Pad (Fin d) → RC.Net.Pad (Fin d) → RC.Net.Pad (Fin d) → Prop),
        I.card ≤ C*n → (∀ e ∈ W, ∀ i, A.role w e i ∈ I) →
        (∀ x, (I.filter fun i => g i = x).card ≤ M) →
        RC.Net.Bound q b →
        (∀ e ∈ W, q (g (A.role w e 0)) (g (A.role w e 1)) (g (A.role w e 2))) →
        (W.card : ℝ) < ε*(n:ℝ)^2
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem keep_lim (s : Survey P G F Y) (Z : B.Routing) :
    ∃ C : ℕ, ∀ᶠ i in F, ∀ I : Finset (A.keep (Y i)), I.card ≤ C*(Y i).R := by
  obtain ⟨b,_,h⟩ := s.count Z A.K
  refine ⟨⌈b⌉₊,?_⟩
  filter_upwards [h] with i hi
  intro I
  apply (card_le_card_of_injOn Subtype.val
    (fun l _ => (A.mem_keep.mp l.property).1) Subtype.val_injective.injOn).trans
  exact_mod_cast hi.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil b) (Nat.cast_nonneg _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 500000 in
theorem cluster (s : Survey P G U (rootView ν)) (Z : B.Routing) (hv : P.Generic v)
    (hc : P.SparseCoincidences) {p : B.Node} (hp : B.chosen D p)
    {O : Set (Fin 3 → Feature d)} (hu : IsOpen O) (ho : P.feature v ∘ B.atRole p ∈ O) :
    ∃ (M C : ℕ) (ε : ℝ), 0 < ε ∧ ∀ᶠ n in U,
      ∃ (W : Finset (A.marks (rootView ν n))) (I : Finset (A.keep (rootView ν n))),
      I.card ≤ C*n ∧ (∀ b ∈ W, ∀ r, A.role (rootView ν n) b r ∈ I) ∧
      Multiplicity I (A.m (rootView ν n)) (A.h (rootView ν n)) M ∧
      ε*(n:ℝ)^2 ≤ W.card ∧ ∀ b ∈ W, P.feature v ∘ B.atRole b.val ∈ O := by
  obtain ⟨γ,hγ,hh⟩ := A.recurrent s Z hv hp hu ho
  obtain ⟨M,hm⟩ := hc A.K _ (half_pos hγ)
  obtain ⟨C,hC⟩ := A.keep_lim s Z
  refine ⟨M,C,γ/2,half_pos hγ,?_⟩
  filter_upwards [hh,hm,hC,s.scale] with n hn hm' hC' hs
  obtain ⟨V,hcard,hV⟩ := hn
  obtain ⟨E,hE,hE'⟩ := hm'
  let w := rootView ν n
  let W := (V \ E).subtype fun b => b ∈ A.marks w
  refine ⟨W,A.usedBy W,hC' _,fun b hb r => A.mem_usedBy.mpr ⟨b,hb,r,rfl⟩,
    A.limited hs ?_,?_,?_⟩
  · intro b hb
    obtain ⟨_,he⟩ := mem_sdiff.mp (mem_subtype.mp hb)
    have ht := mem_nodes.mp (A.mem_marks.mp b.property).1
    change b.val.val ∈ box 0 (A.K*n) at ht
    exact hE' b.val ht he
  · have hh : (V \ E).card ≤ W.card := by
      unfold W
      rw [card_subtype]
      exact card_le_card (fun p hp => mem_filter.mpr ⟨hp,(hV p (mem_sdiff.mp hp).1).1⟩)
    have hh' : (V.card:ℝ) ≤ W.card+(E.card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := V) (t := E)).trans
        (Nat.add_le_add_right hh _)
    change γ*(n:ℝ)^2 ≤ V.card at hcard
    linarith only [hh',hcard,hE]
  intro b hb
  exact (hV b.val (mem_sdiff.mp (mem_subtype.mp hb)).1).2
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end
section
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ} {ν : ℕ → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def misses (p : MvPolynomial (Fin d) ℝ) (t : ℝ) : Set (Fin 3 → Feature d) :=
  {z | MvPolynomial.eval (joinPoint (z 0).1 (z 1).1 t) p ≠ 0}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem misses_open (p : MvPolynomial (Fin d) ℝ) (t : ℝ) : IsOpen (misses p t) := by
  exact isOpen_ne_fun ((MvPolynomial.continuous_eval p).comp (by
    unfold joinPoint
    fun_prop)) continuous_const
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem refine_fiber {A V : Type*} [DecidableEq V] {I : Finset A} {m h : A → ℝ} {M : ℕ}
    (hg : Multiplicity I m h M) (g : A → V)
    (hf : ∀ i k, g i = g k → m i = m k ∧ h i = h k) :
    ∀ x, (I.filter fun i => g i = x).card ≤ M := by
  intro x
  by_cases hn : (I.filter fun i => g i = x).Nonempty
  · obtain ⟨i,hi⟩ := hn
    apply le_trans _ (hg (m i) (h i))
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,hf j i ((mem_filter.mp hj).2.trans
      (mem_filter.mp hi).2.symm)⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _
namespace Cut
variable (A : Cut P G)
open RC
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 700000 in
include A in
theorem live_span (hsparse : SecantSparse S)
    (s : Survey P G U (rootView ν)) (Z : B.Routing) (hv : P.Generic v)
    (hc : P.SparseCoincidences) (h : ListData G B v) (b : ℕ) :
    Slope.SpanClosed (liveRole P) (vec D v) b := by
  intro p _ hzero e t
  by_contra ht
  obtain ⟨j,hj⟩ := h.slope
  let T := {z : Fin 3 → Feature d |
    (∃ i, B.chosen D i ∧ z = P.feature v ∘ B.atRole i) ∧ z ∈ misses p t}
  have hn : T.Nonempty := ⟨_,⟨e.val,e.property,rfl⟩,ht⟩
  let x (r : Fin 3) (z : Fin 3 → Feature d) := (z r).1
  have hx (r) : Continuous (x r) := (continuous_apply r).fst
  have he (z) (hz : z ∈ T) : Net.Triple p j (x 0 z) (x 1 z) (x 2 z) := by
    obtain ⟨⟨i,hi,rfl⟩,hz⟩ := hz
    let y := v ∘ B.atRole i
    have hh (r) : y r j = (B.slope ∘ B.atRole i) r := hj _ (P.good.chosen_live hi r)
    have h' : Function.Injective (fun r => y r j) := by
      rw [show (fun r => y r j) = B.slope ∘ B.atRole i from funext hh]
      exact injective_role P _
    have hp (r) : MvPolynomial.eval (y r) p = 0 := hzero ⟨_,P.good.chosen_live hi r⟩
    refine ⟨h'.ne (by decide : (0 : Fin 3) ≠ 1),h'.ne (by decide : (1 : Fin 3) ≠ 2),
      h'.ne (by decide : (2 : Fin 3) ≠ 0),hp 0,hp 1,hp 2,?_,t,hz⟩
    change y 2 = Net.line (y 0) (y 1) (Net.coeff j (y 0) (y 1) (y 2))
    unfold Net.coeff
    rw [hh,hh,hh]
    exact funext fun k => detTest_join (h.redraws i hi k) ((injective_role P i).ne (by decide)) 2
  obtain ⟨O,ho,⟨z,⟨⟨i,hi,rfl⟩,hz⟩,hu⟩,H,hH,l,r,hl,hr'⟩ :=
    Net.chart hn (hx 0) (hx 1) (hx 2) he
  obtain ⟨M,C,ε,hε,hw⟩ := A.cluster s Z hv hc hi ((misses_open p t).inter ho) ⟨hz,hu⟩
  obtain ⟨n,hW,hb⟩ := (hw.and (hsparse A ν d l M C ε hε)).exists
  obtain ⟨W,I,hI,hkeep,hm,hw',hf⟩ := hW
  let w := rootView ν n
  obtain ⟨u,hu,hu'⟩ := Net.shrink I (A.h w) hH
  let g (i : A.keep w) := (A.feat w v i,u * A.h w i)
  apply not_lt_of_ge hw'
  refine hb W I g r hI hkeep (refine_fiber hm g ?_) hl ?_
  · intro i k eq
    refine ⟨?_,mul_left_cancel₀ hu (congrArg Prod.snd eq)⟩
    rw [m,m,←hj _ (A.live i.property),←hj _ (A.live k.property)]
    exact congrFun (congrArg Prod.fst eq) j
  intro b hb
  have hsel := A.selected_live w b
  have h (k) : v (B.atRole b.val k) j = (A.m w ∘ A.role w b) k :=
    hj _ (P.good.chosen_live hsel k)
  refine hr' (P.feature v ∘ B.atRole b.val) ⟨⟨⟨_,hsel,rfl⟩,(hf b hb).1⟩,(hf b hb).2⟩
    _ (hu' _ (hkeep b hb 0)) _ (hu' _ (hkeep b hb 1)) _ (hu' _ (hkeep b hb 2)) ?_
  have hx' := detTest_join (redraw_iff.mp (redraw_offset _ _ _ _ (A.incident w)) b)
    ((injective_role P b.val).ne (by decide)) 2
  change u * (A.h w ∘ A.role w b) 2 = u * (A.h w ∘ A.role w b) 0 +
    Net.coeff j (v (B.atRole b.val 0)) (v (B.atRole b.val 1)) (v (B.atRole b.val 2)) *
    (u * (A.h w ∘ A.role w b) 1 - u * (A.h w ∘ A.role w b) 0)
  unfold Net.coeff
  rw [h,h,h,hx']
  ring
end Cut
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem SecantSparse.setting (hs : SecantSparse S) {k : ℕ} (hr : S.Real k) : Setting S k := by
  refine ⟨hr,?_⟩
  intro D G B d v h Q
  obtain ⟨P,hg,hc,_⟩ := h.root.rich.physical h.root.trace
  have hv := P.measured h.measured
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨ν,hν⟩ := global_views h.root.rich hg
  have s : Survey P G U (rootView ν) := hν.mono U_le
  obtain ⟨A,_,_⟩ := s.good_windows Z (fun _ => rfl) (reachDisk P.A) le_rfl
  exact A.live_span hs s Z hv hc h 3
end OrchardTriple.FiniteRank.Sweep
end
end
section
open Finset Filter EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Rooted Arrays Sweep
open OrchardRoots.Motion (Line Marks Curve value Marked)
variable {L a δ : ℝ} {S : Patches L a δ} {F : Family} {R : GraphPatch F L a}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {A : Cut P G} {w : View} {k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Ledger (F : Family) where
  id : (EuclideanSpace ℝ (Fin 2)) → Line
  p : Marks
  distinct : Set.InjOn id ↑F.centers
  chosen : ∀ z ∈ F.centers, ∀ r, p (id z) r = xy (port F r z)
  rows : Marked (F.points.image xy) (F.centers.image id) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def hits (F : Family) (q : Curve) (z : (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i, value q (xy (port F i z)) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tally (R : GraphPatch F L a) (c : Index) (r : ℕ) (q : Curve) :=
  (F.centers.filter fun z => R.siteIndex z ∈ box c r ∧ hits F q z).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Escapes (S : Patches L a δ) : Prop :=
  ∀ K H : ℕ, ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in U,
    ∀ (c : Index) (q : Curve), Irreducible q → q.totalDegree = 3 →
      H * tally (S.patch n) c (K*r) q < r^2
namespace Sweep.Cut
variable (A : Cut P G) (w : View)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def source (n : ℕ) (i : A.keep w) := xy (B.labelSeq i.val n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def orig (n : ℕ) (e : A.marks w) := B.z e.val n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem original_site (e : A.marks w) (n) : A.orig w n e ∈ (S.fam n).centers :=
  B.z_mem e.val n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem original_label (i : A.keep w) (n) : A.source w n i ∈ (S.fam n).points.image xy :=
  mem_image_of_mem _ ((S.patch n).subset (B.label_mem i.val n))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem labels_exact :
    ∀ᶠ n in U, Function.Injective (A.source w n) := by
  have h (i j : A.keep w) : ∀ᶠ n in U, A.source w n i = A.source w n j → i = j := by
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    exact (B.label_distinct (fun he => h (Subtype.ext he))).mono fun _ ht e =>
      False.elim (ht (xy.injective e))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with n hn
  exact fun _ _ => hn _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem locations_exact :
    ∀ᶠ n in U, Function.Injective (A.orig w n) ∧ ∀ e : A.marks w,
      B.base n + e.val.val = (S.patch n).siteIndex (A.orig w n e) ∧
      ∀ j, xy (port (S.fam n) j (A.orig w n e)) = A.source w n (A.role w e j) := by
  have hh (e : A.marks w) := (B.record e.val).and
    (eventually_all.mpr fun i => B.label_realized (e.val,i))
  filter_upwards [eventually_all.mpr hh] with n hn
  constructor
  · intro x y h
    have hx := (hn x).1
    have hy := (hn y).1
    change B.z x.val n = B.z y.val n at h
    rw [h,←hy] at hx
    exact Subtype.ext (Subtype.ext (add_left_cancel hx))
  exact fun e => ⟨(hn e).1,fun j => congrArg xy ((hn e).2 j)⟩
end Sweep.Cut
end OrchardTriple.FiniteRank
end
end
section
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Tiling
variable {m n a b c : ℕ} {i j : Index}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def key (m : ℕ) (i : Index) : Index := (i.1/m,i.2/m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def interval (m : ℕ) (x : ℤ) := Ico (x*m) ((x+1)*m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tile (m : ℕ) (i : Index) := interval m i.1 ×ˢ interval m i.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma member (mp : 0 < m) {x b : ℤ} (eq : x / (m:ℤ) = b) : x ∈ interval m b := by
  subst b
  have h : (0:ℤ) < m := by exact_mod_cast mp
  exact mem_Ico.mpr ⟨Int.ediv_mul_le _ h.ne',Int.lt_ediv_add_one_mul_self _ h⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma key_mem (mp : 0 < m) (eq : key m i = j) : i ∈ tile m j :=
  mem_product.mpr ⟨member mp (congrArg Prod.fst eq),member mp (congrArg Prod.snd eq)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma tile_card (m : ℕ) (j : Index) : (tile m j).card = m^2 := by
  have aux (x : ℤ) : (interval m x).card = m := by
    rw [interval,Int.card_Ico,add_mul,one_mul,add_sub_cancel_left,Int.toNat_natCast]
  rw [tile,card_product,aux,aux,sq]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma coarse (m : ℕ) (i : Index) : key 16 (key m i) = key (16*m) i := by
  simp only [key,Int.natCast_mul,Int.ediv_ediv_of_nonneg (Int.natCast_nonneg m),
    mul_comm (m:ℤ)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def radius (a m n : ℕ) := a*n/m+1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma side (a : ℕ) (mn : m ≤ n) :
    m*(2*radius a m n+1) ≤ (2*a+3)*n := by
  have h := Nat.mul_div_le (a*n) m
  unfold radius
  linarith only [h,mn]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma limit (mp : 0 < m) {x : ℤ} (lo : -((a*n:ℕ):ℤ) ≤ x)
    (hi : x ≤ ((a*n:ℕ):ℤ)) :
    -((radius a m n : ℕ) : ℤ) ≤ x/m ∧ x/m ≤ (radius a m n : ℤ) := by
  let y : ℤ := a*n
  have pos : (0:ℤ) < m := by exact_mod_cast mp
  have u : (radius a m n : ℤ) = y/m+1 := by simp [radius,y,Int.natCast_ediv]
  have ht := Int.lt_ediv_add_one_mul_self y pos
  change -y ≤ x at lo
  change x ≤ y at hi
  rw [u]
  constructor
  · rw [Int.le_ediv_iff_mul_le pos,neg_mul]
    omega
  have v := (Int.ediv_lt_iff_lt_mul pos).mpr (hi.trans_lt ht)
  exact v.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma within (mp : 0 < m) (h : i ∈ box 0 (a*n)) :
    key m i ∈ box 0 (radius a m n) := by
  rw [mem_box] at h ⊢
  simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add] at h ⊢
  exact ⟨limit mp h.1.1 h.1.2,limit mp h.2.1 h.2.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma shift (mp : 0 < m) {x y : ℤ} (h : x ≤ y + ((a*m:ℕ):ℤ)) :
    x/m ≤ y/(m:ℤ)+(a:ℤ) := by
  have pos : (0:ℤ) < m := by exact_mod_cast mp
  have ht := Int.lt_ediv_add_one_mul_self y pos
  apply Int.lt_add_one_iff.mp
  rw [Int.ediv_lt_iff_lt_mul pos,add_right_comm,add_mul _ (a:ℤ)]
  rw [Int.natCast_mul] at h
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma near (mp : 0 < m) (h : i ∈ box j (a*m)) : key m i ∈ box (key m j) a := by
  rw [mem_box] at h ⊢
  exact ⟨⟨sub_le_iff_le_add.mpr (shift mp (sub_le_iff_le_add.mp h.1.1)),shift mp h.1.2⟩,
    ⟨sub_le_iff_le_add.mpr (shift mp (sub_le_iff_le_add.mp h.2.1)),shift mp h.2.2⟩⟩
end Tiling
end OrchardTriple.FiniteRank
end
end
section
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Tiling
namespace GraphPatch
variable {F : Family} {L a : ℝ} {m n K B : ℕ} {i j : Index}
    (R : GraphPatch F L a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stamp (m : ℕ) (z : (EuclideanSpace ℝ (Fin 2))) := key m (R.siteIndex z)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tag (m : ℕ) (f : Flag F) := R.stamp m f.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def band (m : ℕ) (f : Flag F) := ⌊R.credit f / m⌋
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bands (m : ℕ) : Finset ℤ :=
  Icc (-((radius (cap L) m R.labels.card : ℕ) : ℤ)) (radius (cap L) m R.labels.card : ℕ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def breadth (L a : ℝ) := ⌈1/(sep L a/2)⌉₊ + 4
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem band_mem (mp : 0 < m) (f : Flag F) : R.band m f ∈ R.bands m := by
  rw [bands,mem_Icc,band,Int.floor_div_natCast]
  obtain ⟨lo,hi⟩ := mem_Icc.mp (R.budget_mem (label f) (R.flag_bound f))
  exact Tiling.limit mp lo hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bands_card (mn : m ≤ R.labels.card) :
    m*(R.bands m).card ≤ (2*cap L+3)*R.labels.card := by
  have h : (R.bands m).card = 2*radius (cap L) m R.labels.card+1 := by
    rw [bands,Int.card_Icc]
    omega
  rw [h]
  exact side _ mn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma same_credit {f g : Flag F} (mp : 0 < m) (hl : label f = label g)
    (hb : R.band m f = R.band m g) :
    gap (R.flagRank f) (R.flagRank g) ≤ m := by
  have ht := floor_cell (Nat.cast_pos.mpr mp) hb
  rcases le_total (R.abscissa f) (R.abscissa g) with hx|hx
  · exact (R.flag_gap hl hx).trans ((le_abs_self _).trans ht.le)
  rw [gap_comm]
  exact (R.flag_gap hl.symm hx).trans ((le_abs_self _).trans (by rw [abs_sub_comm];exact ht.le))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slack (h : ℝ) (hh : 0 < h) (mp : 0 < m) :
    ⌈((m:ℝ)+4*h)/h⌉₊ ≤ (⌈1/h⌉₊ + 4)*m := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast mp
  rw [Nat.ceil_le,add_div,mul_div_cancel_right₀ _ hh.ne']
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right (Nat.le_ceil (1/h)) (Nat.cast_nonneg (α := ℝ) m)
  rw [one_div,inv_mul_eq_div] at h₁
  rw [one_div]
  linarith only [h₁,hm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma close_tags {f g : Flag F} (mp : 0 < m) (hl : label f = label g)
    (hb : R.band m f = R.band m g) : R.tag m g ∈ box (R.tag m f) (breadth L a) := by
  let h := sep L a/2
  have hh : 0 < h := half_pos R.sep_pos
  let p := R.siteIndex f.1
  let q := R.siteIndex g.1
  have f₀ : gap (lattice h p) (R.flagRank f) < 2*h := cell_error hh _
  have g₀ : gap (lattice h q) (R.flagRank g) < 2*h := cell_error hh _
  rw [gap_comm] at g₀
  have dist : gap (lattice h p) (lattice h q) ≤ m+4*h := by
    linarith only [f₀,g₀,R.same_credit mp hl hb,
      gap_triangle (lattice h p) (R.flagRank f) (R.flagRank g),
      gap_triangle (lattice h p) (R.flagRank g) (lattice h q)]
  exact Tiling.near mp (box_mono (slack h hh mp) (mem_box_of_gap hh dist))
end GraphPatch
end OrchardTriple.FiniteRank
end
end
section
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Tiling
namespace GraphPatch
variable {F : Family} {L a : ℝ} {m n K B : ℕ} {i j : Index}
    (R : GraphPatch F L a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def witness (m : ℕ) (i : (EuclideanSpace ℝ (Fin 2))) (j : Index) : Prop :=
  ∃ f : Flag F, label f = i ∧ R.tag m f = j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stations (m : ℕ) (b : ℤ) (i : (EuclideanSpace ℝ (Fin 2))) :=
  (univ.filter (fun f : Flag F => label f = i ∧ R.band m f = b)).image (R.tag m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def places (L a : ℝ) := (2*breadth L a+1)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rate (L a : ℝ) := places L a * (2*cap L+3)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma stations_le (mp : 0 < m) (b : ℤ) (i : (EuclideanSpace ℝ (Fin 2))) :
    (R.stations m b i).card ≤ places L a := by
  rcases (R.stations m b i).eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hf).2
  rw [places,←card_box (R.tag m f)]
  apply card_le_card
  intro q hq
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hq
  obtain ⟨k₁,k₂⟩ := (mem_filter.mp hg).2
  exact R.close_tags mp (h₁.trans k₁.symm) (h₂.trans k₂.symm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma visited (mp : 0 < m) (mn : m ≤ R.labels.card) (V : Finset Index) (i : (EuclideanSpace ℝ (Fin 2))) :
    m*(V.filter (R.witness m i)).card ≤ rate L a*R.labels.card := by
  have hc : V.filter (R.witness m i) ⊆ (R.bands m).biUnion (fun b => R.stations m b i) := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨_,R.band_mem mp f,mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,hf,rfl⟩)⟩
  have hh := sum_le_sum (s := R.bands m) fun b _ => R.stations_le mp b i
  rw [sum_const,smul_eq_mul] at hh
  refine (Nat.mul_le_mul_left m ((card_le_card hc).trans (card_biUnion_le.trans hh))).trans ?_
  rw [←mul_assoc,mul_comm _ (places L a),rate,mul_assoc (places L a)]
  exact Nat.mul_le_mul_left _ (R.bands_card mn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pool (m : ℕ) (j : Index) :=
  (R.labels.filter fun i => R.witness m i j).image xy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma incidence {I J : Type} (A : Finset I) (V : Finset J) (r : I → J → Prop) :
    (∑ j ∈ V, (A.filter fun i => r i j).card) = ∑ i ∈ A, (V.filter (r i)).card := by
  simp only [Finset.card_filter]
  rw [sum_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pool_le (mp : 0 < m) (mn : m ≤ R.labels.card) (V : Finset Index) :
    m*(∑ j ∈ V, (R.pool m j).card) ≤ rate L a * R.labels.card^2 := by
  simp only [pool,card_image_of_injective _ xy.injective]
  rw [incidence _ _ (R.witness m),mul_sum]
  have h := sum_le_sum (s := R.labels) fun i _ => R.visited mp mn V i
  rw [sum_const,smul_eq_mul] at h
  exact h.trans_eq (by ring)
end GraphPatch
end OrchardTriple.FiniteRank
end
end
section
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Tiling
namespace GraphPatch
variable {F : Family} {L a : ℝ} {m n K B : ℕ} {i j : Index}
    (R : GraphPatch F L a)
open OrchardRoots.Cascade
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
local instance (priority := high) : DecidableEq Index := fun _ _ => Classical.propDecidable _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def ends (F : Family) (z : (EuclideanSpace ℝ (Fin 2))) := (xy (port F 0 z),xy (port F 1 z))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def charge (L a : ℝ) := rate L a + (2*outer L a+3)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma size_bound (mp : 0 < m) (mn : m ≤ R.labels.card) :
    m^2*(F.centers.image (R.stamp m)).card ≤ (2*outer L a+3)^2*R.labels.card^2 := by
  have sub : F.centers.image (R.stamp m) ⊆ box 0 (radius (outer L a) m R.labels.card) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact within mp (R.siteIndex_mem hu)
  refine (Nat.mul_le_mul_left _ (card_le_card sub)).trans ?_
  rw [card_box,←mul_pow,←mul_pow]
  exact Nat.pow_le_pow_left (side _ mn) 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma window_cap (mp : 0 < m) (j : Index) :
    (part F.centers (R.stamp m) j).card ≤ m^2 := by
  rw [←tile_card m j]
  apply card_le_card_of_injOn R.siteIndex
  · exact fun i hi => key_mem mp (mem_filter.mp hi).2
  exact R.siteIndex_inj.mono (show (↑(part F.centers (R.stamp m) j) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
    ↑F.centers from filter_subset ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma inside {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ part F.centers (R.stamp m) j) (i : Fin 3) :
    xy (port F i z) ∈ R.pool m j := by
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact mem_image_of_mem xy (mem_filter.mpr ⟨(R.through z hz i).1,
    (⟨z,hz⟩,i),rfl,he⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tree : Rank.Tree F.centers (ends F) R.stamp R.pool R.labels.card (charge L a) := by
  refine ⟨fun _ _ _ _ _ hi => mem_product.mpr ⟨R.inside hi 0,R.inside hi 1⟩,
    fun _ mp _ => R.window_cap mp,?_,?_⟩
  · intro w wp wn
    have h₁ := R.pool_le wp wn (F.centers.image (R.stamp w))
    have h₂ := R.size_bound wp wn
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_add,charge,add_mul]
    exact Nat.add_le_add h₁ ((show w*((F.centers.image (R.stamp w)).card*w) =
      w^2*(F.centers.image (R.stamp w)).card by ring).le.trans h₂)
  intro w _ _ q
  have h : (part F.centers (R.stamp (16*w)) q).image (R.stamp w) ⊆ Tiling.tile 16 q := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    apply key_mem (by decide : 0 < 16)
    rw [stamp,coarse]
    exact (mem_filter.mp hi).2
  exact (card_le_card h).trans_eq (tile_card 16 q)
end GraphPatch
end OrchardTriple.FiniteRank
end
end
section
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Tiling
namespace GraphPatch
variable {F : Family} {L a : ℝ} {m n K B : ℕ} {i j : Index}
    (R : GraphPatch F L a)
open OrchardRoots.Motion (Curve)
open OrchardRoots.Cascade
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
local instance (priority := high) : DecidableEq Index := fun _ _ => Classical.propDecidable _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def field := R.labels.image xy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def eligible (V : Finset (ℝ × ℝ)) : Prop :=
  ∃ q : Curve, Irreducible q ∧ q.totalDegree = 3 ∧ V = trace R.field q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def covered (F : Family) (V : Finset (ℝ × ℝ)) (z : (EuclideanSpace ℝ (Fin 2))) :=
  ∀ i, xy (port F i z) ∈ V
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dispersed (D : ℕ) : Prop :=
  ∀ q : Curve, Irreducible q → q.totalDegree = 3 →
    D*(trace R.field q).card ≤ R.labels.card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem recast {X : Type} {u v : DecidableEq X} {A B : Finset X} {M : ℕ}
    (h : letI := u; (A ∩ B).card ≤ M) : (letI := v; (A ∩ B).card ≤ M) := by
  rw [Subsingleton.elim v u]
  exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem palette (h : R.Straight) :
    Rank.Palette (ends F) F.centers R.eligible (covered F) id 9 := by
  refine ⟨?_,fun V _ z _ hz => mem_product.mpr ⟨hz 0,hz 1⟩,?_⟩
  · intro z hz w hw eq
    exact GraphPatch.unique_pair h hz hw (by decide : (0 : Fin 3) ≠ 1)
      (xy.injective (congrArg Prod.fst eq)) (xy.injective (congrArg Prod.snd eq))
  rintro V ⟨q,hq,dq,rfl⟩ W ⟨u,hu,du,rfl⟩ ne
  exact recast (trace_bound hq hu dq du ne)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Clear (U : Finset (EuclideanSpace ℝ (Fin 2))) (t : ℕ) :=
  Rank.Thin U R.stamp R.eligible (covered F) 9 t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trim (h : R.Straight) (t l : ℕ) (tp : 0 < t)
    (large : Rank.width 9 (2^l*t) ≤ R.labels.card) (few : R.dispersed ((2^l*t)^2)) :
    ∃ U ⊆ F.centers, t*F.centers.card ≤ t*U.card+34*charge L a*R.labels.card^2 ∧
      ∀ i ≤ l, R.Clear U (2^i*t) := by
  apply Rank.several R.tree (R.palette h) (by decide) t l tp large
  rintro _ ⟨q,hq,dq,rfl⟩
  exact few q hq dq
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma through_trace {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ F.centers) {q : Curve} (h : hits F q z) :
    covered F (trace R.field q) z := by
  intro i
  exact mem_filter.mpr ⟨mem_image_of_mem _ (R.through z hz i).1,h i⟩
end GraphPatch
end OrchardTriple.FiniteRank
end
end
section
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Tiling
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def subFamily (F : Family) (U : Finset (EuclideanSpace ℝ (Fin 2))) : Family := ⟨F.points,U,F.mark⟩
namespace GraphPatch
variable {F : Family} {L a : ℝ} {m n K B : ℕ} {i j : Index}
    (R : GraphPatch F L a)
variable {U : Finset (EuclideanSpace ℝ (Fin 2))} {t k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def selectSites (h : U ⊆ F.centers) : GraphPatch (subFamily F U) L a where
  one_le := R.one_le
  pos := R.pos
  small := R.small
  labels := R.labels
  subset := R.subset
  loc := R.loc
  inj := R.inj.mono h
  horiz _ hz := R.horiz _ (h hz)
  graph := R.graph
  slope := R.slope
  height_bound := R.height_bound
  slope_bound := R.slope_bound
  slope_lip := R.slope_lip
  taylor := R.taylor
  through _ hz := R.through _ (h hz)
  transverse _ hz _ hw := R.transverse _ (h hz) _ (h hw)
  pair := R.pair
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem original (hr : R.Real k) (h : U ⊆ F.centers) : (R.selectSites h).Real k :=
  ⟨hr.straight,hr.cap,hr.projects⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem recorded (hl : Nonempty (Ledger F)) (h : U ⊆ F.centers) :
    Nonempty (Ledger (subFamily F U)) := by
  obtain ⟨q⟩ := hl
  exact ⟨⟨q.id,q.p,q.distinct.mono h,fun _ hz => q.chosen _ (h hz),
    fun j hj => q.rows j (image_mono _ h hj)⟩⟩
open OrchardRoots.Motion (Curve)
open OrchardRoots.Cascade
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def winners (U : Finset (EuclideanSpace ℝ (Fin 2))) (c : Index) (s : ℕ) (q : Curve) :=
  U.filter fun z => R.siteIndex z ∈ box c s ∧ hits F q z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem wins {c : Index} {s : ℕ} {q : Curve} {z : (EuclideanSpace ℝ (Fin 2))} (h : z ∈ R.winners U c s q) :
    z ∈ U ∧ R.siteIndex z ∈ box c s ∧ hits F q z := mem_filter.mp h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma tally_eq (h : U ⊆ F.centers) (c : Index) (s : ℕ) (q : Curve) :
    tally (R.selectSites h) c s q = (R.winners U c s q).card := by
  unfold tally winners
  congr 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
local instance (priority := high) : DecidableEq Index := fun _ _ => Classical.propDecidable _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem window_bound (h : U ⊆ F.centers) (ht : R.Clear U t)
    (tp : 0 < t) (c : Index) {r : ℕ} (small : r ≤ Rank.width 9 t)
    (q : Curve) (hq : Irreducible q) (dq : q.totalDegree = 3) :
    t*tally (R.selectSites h) c (K*r) q ≤ (2*K+1)^2*(Rank.width 9 t)^2 := by
  let m := Rank.width 9 t
  have mp : 0 < m := by unfold m Rank.width;positivity
  let W := R.winners U c (K*r) q
  rw [tally_eq]
  have sub : W.image (R.stamp m) ⊆ box (key m c) K := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact Tiling.near mp (box_mono (Nat.mul_le_mul_left K small) (R.wins hz).2.1)
  rw [all_parts sub,mul_sum,←card_box (key m c) K,←smul_eq_mul (box _ _).card,←sum_const]
  apply sum_le_sum
  intro j _
  have card : part W (R.stamp m) j ⊆
      (part U (R.stamp m) j).filter (covered F (trace R.field q)) := by
    intro i hi
    obtain ⟨hw,he⟩ := mem_filter.mp hi
    obtain ⟨hu,_,hv⟩ := R.wins hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,he⟩,R.through_trace (h hu) hv⟩
  exact (Nat.mul_le_mul_left _ (card_le_card card)).trans (ht j _ ⟨q,hq,dq,rfl⟩)
end GraphPatch
end OrchardTriple.FiniteRank
end
end
section
open Finset Filter
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open OrchardRoots.Cascade
open OrchardRoots.Motion (Curve)
namespace Tiling
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scale (t i : ℕ) := 2^i*t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma grows {t : ℕ} (tp : 0 < t) (i : ℕ) : i < scale t i :=
  Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ tp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma expanding (t : ℕ) : t ≤ Rank.width 9 t := by
  by_cases e : t = 0
  · simp [e]
  have a : t ≤ (t^2)^4 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  exact a.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 65536*9))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma choice {t : ℕ} (tp : 0 < t) (K H : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ i : ℕ, r ≤ Rank.width 9 (scale t i) ∧
      H*((2*K+1)^2*(Rank.width 9 (scale t i))^2) < scale t i * r^2 := by
  let x := H*(2*K+1)^2*256^2
  filter_upwards [eventually_gt_atTop (Rank.width 9 (x+t))] with r large
  have ex : ∃ i : ℕ, r ≤ Rank.width 9 (scale t i) :=
    ⟨r,(grows tp r).le.trans (expanding _)⟩
  let i := Nat.find ex
  have mn : r ≤ Rank.width 9 (scale t i) := Nat.find_spec ex
  have high : x+t < scale t i := by
    by_contra! lo
    apply large.not_ge
    exact mn.trans (by unfold Rank.width;gcongr)
  have rp : 0 < r := lt_of_le_of_lt (Nat.zero_le _) large
  have upper : Rank.width 9 (scale t i) ≤ 256*r := by
    have pos : i ≠ 0 := by
      intro hi
      rw [hi,scale,pow_zero,one_mul] at high
      omega
    have sm : Rank.width 9 (scale t (i-1)) < r :=
      Nat.lt_of_not_ge (Nat.find_min ex (show i-1 < i by omega))
    have eq : scale t i = 2*scale t (i-1) := by
      unfold scale
      rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ i)]
    rw [eq]
    exact (by ring : 65536*9*((2*scale t (i-1))^2)^4 =
      256*(65536*9*((scale t (i-1))^2)^4)).le.trans (Nat.mul_le_mul_left 256 sm.le)
  refine ⟨i,mn,?_⟩
  calc
    _ ≤ H*((2*K+1)^2*(256*r)^2) := by gcongr
    _ = x*r^2 := by unfold x;ring
    _ < scale t i*r^2 := Nat.mul_lt_mul_of_pos_right ((Nat.le_add_right x t).trans_lt high) (sq_pos_of_pos rp)
end Tiling
open Tiling
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Kept {F : Family} {L a : ℝ} (R : GraphPatch F L a) (t l : ℕ) :=
  ∀ i ≤ l, ∀ (K r : ℕ) (c : Index), r ≤ Rank.width 9 (scale t i) →
    ∀ q : Curve, Irreducible q → q.totalDegree = 3 →
      scale t i*tally R c (K*r) q ≤ (2*K+1)^2*(Rank.width 9 (scale t i))^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem kept_escape {L a δ : ℝ} {S : Patches L a δ} {t : ℕ} (tp : 0 < t)
    (hk : ∀ n, Kept (S.patch n) t n) : Escapes S := by
  intro K H
  filter_upwards [Tiling.choice tp K H] with r hr
  obtain ⟨i,small,bound⟩ := hr
  filter_upwards [(eventually_ge_atTop i).filter_mono Arrays.U_le] with n hn
  intro c q hq dq
  have hi := hk n i hn K r c small q hq dq
  apply Nat.lt_of_mul_lt_mul_left (a := scale t i)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left H hi).trans_lt bound
end OrchardTriple.FiniteRank
end
end
section
open Finset Filter EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open OrchardRoots.Cascade
open OrchardRoots.Motion (Curve)
open Tiling
variable {L a : ℝ} {k C t m n : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma retention {T U K : ℕ} (tp : 0 < t) (ht : 68*C*K ≤ t)
    (dense : n^2 ≤ C*T) (loss : t*T ≤ t*U+34*K*n^2) :
    n^2 ≤ 2*C*U := by
  apply Nat.le_of_mul_le_mul_left _ tp
  have h := (Nat.mul_le_mul_left t dense).trans_eq (mul_left_comm ..)
  have h' := h.trans (Nat.mul_le_mul_left C loss)
  have extra := Nat.mul_le_mul_right (n^2) ht
  linarith only [h',extra]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Counter (L a : ℝ) (k C : ℕ) : Prop :=
  ∀ N M : ℕ, 0 < M → ∃ (F : Family) (R : GraphPatch F L a),
    R.Real k ∧ Nonempty (Ledger F) ∧ N ≤ R.labels.card ∧
    R.labels.card^2 ≤ C*F.centers.card ∧ R.dispersed M
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Counter.level (h : Counter L a k C) (tp : 0 < t) (ht : 68*C*GraphPatch.charge L a ≤ t)
    (n : ℕ) :
    ∃ (F : Family) (R : GraphPatch F L a), R.Real k ∧ Nonempty (Ledger F) ∧
      n+1 ≤ R.labels.card ∧ R.labels.card^2 ≤ 2*C*F.centers.card ∧ Kept R t n := by
  obtain ⟨F,R,hR,hl,hn,hd,hf⟩ :=
    h (max (n+1) (Rank.width 9 (2^n*t))) ((2^n*t)^2) (by positivity)
  obtain ⟨U,hu,loss,all⟩ := R.trim hR.straight t n tp ((le_max_right _ _).trans hn) hf
  refine ⟨subFamily F U,R.selectSites hu,R.original hR hu,GraphPatch.recorded hl hu,
    (le_max_left _ _).trans hn,retention tp ht hd loss,?_⟩
  intro i hi K r c small q hq dq
  exact R.window_bound hu (all i hi) (by positivity) c small q hq dq
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Counter.sequence (h : Counter L a k C) (cp : 0 < C) :
    ∃ S : Patches L a ((↑(2*C : ℕ) : ℝ)⁻¹), S.Real k ∧
      (∀ n, Nonempty (Ledger (S.fam n))) ∧ Escapes S := by
  let t := 68*C*GraphPatch.charge L a+1
  have tp : 0 < t := Nat.succ_pos _
  choose F R hr hl hn hd ke using fun n => h.level tp (Nat.le_succ _) n
  have h₀ : 0 < ((↑(2*C : ℕ)) : ℝ) := by positivity
  have dense (n) : ((↑(2*C : ℕ)) : ℝ)⁻¹*(R n).n^2 ≤ (F n).centers.card := by
    rw [inv_mul_le_iff₀ h₀,GraphPatch.n]
    exact_mod_cast hd n
  have non (n) : (F n).centers.Nonempty := by
    apply card_pos.mp
    have hh : 0 < (R n).labels.card := (Nat.succ_pos n).trans_le (hn n)
    have hv := (sq_pos_of_pos hh).trans_le (hd n)
    exact Nat.pos_of_mul_pos_left hv
  have grow : Tendsto (fun n => (R n).labels.card) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hn n)) tendsto_id
  let S : Patches L a ((↑(2*C : ℕ) : ℝ)⁻¹) := ⟨F,R,dense,non,inv_pos.mpr h₀,grow⟩
  exact ⟨S,hr,hl,kept_escape (S := S) tp ke⟩
end OrchardTriple.FiniteRank
end
end
section
open Finset Filter EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Rooted Arrays Sweep
open OrchardRoots.Motion (Line Marks Curve value Marked)
variable {L a δ : ℝ} {S : Patches L a δ} {F : Family} {R : GraphPatch F L a}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {A : Cut P G} {w : View} {k : ℕ}
open OrchardRoots.Motion (P)
namespace Transfer
variable {E : Type} [Zero E]
    {σ τ : Type} {b M C n : ℕ} {g : σ → E} {I : Finset σ}
    {f : σ → OrchardRoots.Motion.P} {Z : Finset τ} {p : Marks} {l : τ → Line} {s : τ → Fin 3 → σ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extend (g : σ → E) (hf : Function.Injective f)
    (hg : ∀ x, (I.filter fun i => g i = x).card ≤ M) :
    ∃ v : OrchardRoots.Motion.P → E, OrchardRoots.Net.small (I.image f) v M ∧ ∀ i, v (f i) = g i := by
  let v := Function.extend f g 0
  have hv (i) : v (f i) = g i := hf.extend_apply g 0 i
  refine ⟨v,?_,hv⟩
  intro x
  apply le_trans _ (hg x)
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro y hy
  obtain ⟨hi,he⟩ := mem_filter.mp hy
  obtain ⟨i,hI,rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hI,(hv i).symm.trans he⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rows (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (k C M b : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ H N : ℕ, 0 < H ∧ ∀ {σ τ : Type} {I : Finset σ} {Z : Finset τ} {n : ℕ}
      (s : τ → Fin 3 → σ) (f : σ → OrchardRoots.Motion.P) (p : Marks) (l : τ → Line)
      (g : σ → E) (q : E → E → E → Prop),
      N ≤ n → I.card ≤ n → n^2 ≤ C*Z.card →
      Green69.AtMostOnLine k (I.image f) → Function.Injective f → Function.Injective l →
      (∀ e ∈ Z, ∀ j, s e j ∈ I) → (∀ e ∈ Z, ∀ j, p (l e) j = f (s e j)) →
      (∀ e ∈ Z, Function.Injective (p (l e)) ∧ (∀ j, p (l e) j ∈ l e) ∧
        l e = line[ℝ,p (l e) 0,p (l e) 1]) →
      (∀ x, (I.filter fun i => g i = x).card ≤ M) → RC.Net.Bound q b →
      (∀ e ∈ Z, q (g (s e 0)) (g (s e 1)) (g (s e 2))) →
      ∃ G : Curve, Irreducible G ∧ G.totalDegree = 3 ∧
        ∃ U ⊆ Z, n^2 ≤ H*U.card ∧ ∀ e ∈ U, ∀ j, value G (p (l e) j) = 0 := by
  obtain ⟨H,N,hH,h⟩ := OrchardRoots.Net.secants E k C M b hk hc
  refine ⟨H,N,hH,?_⟩
  intro σ τ I Z n s f p l g q big ni dens cap hf hl hs hp ho hg hq hw
  obtain ⟨v,hv,he⟩ := extend g hf hg
  have rows : Marked (I.image f) (Z.image l) p := by
    intro L hL
    obtain ⟨e,ee,rfl⟩ := mem_image.mp hL
    refine ⟨(ho e ee).1,fun j => ⟨?_,(ho e ee).2.1 j⟩,(ho e ee).2.2⟩
    rw [hp e ee]
    exact mem_image_of_mem _ (hs _ ee _)
  have num : n^2 ≤ C*(Z.image l).card := by rwa [card_image_of_injective _ hl]
  have qr : ∀ L ∈ Z.image l, q (v (p L 0)) (v (p L 1)) (v (p L 2)) := by
    intro L hL
    obtain ⟨e,ee,rfl⟩ := mem_image.mp hL
    simp only [hp e ee,he]
    exact hw _ ee
  obtain ⟨G,hG,hG',V,hV,hD,hT⟩ :=
    h big (card_image_le.trans ni) cap rows num hv hq qr
  let U := Z.filter fun e => l e ∈ V
  have size : V.card ≤ U.card := by
    apply le_trans _ (card_image_le (s := U) (f := l))
    apply card_le_card
    intro L hL
    obtain ⟨e,ee,rfl⟩ := mem_image.mp (hV hL)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ee,hL⟩)
  refine ⟨G,hG,hG',U,filter_subset ..,hD.trans (Nat.mul_le_mul_left H size),?_⟩
  intro e ee j
  have hL := (mem_filter.mp ee).2
  exact hT _ hL _ (rows _ (hV hL) |>.2.1 j).1 (rows _ (hV hL) |>.2.1 j).2
end Transfer
end OrchardTriple.FiniteRank
end
end
section
open Finset Filter EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Rooted Arrays Sweep
open OrchardRoots.Motion (Line Marks Curve value Marked)
variable {L a δ : ℝ} {S : Patches L a δ} {F : Family} {R : GraphPatch F L a}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {A : Cut P G} {w : View} {k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem budget_coeff (C : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℕ, 0 < c ∧ ∀ n w : ℕ, ε*(n:ℝ)^2 ≤ w → ((C+1)*n)^2 ≤ c*w := by
  obtain ⟨c,hc⟩ := exists_nat_gt (((C:ℝ)+1)^2/ε)
  refine ⟨c,Nat.cast_pos.mp ((by positivity : 0 < ((C:ℝ)+1)^2/ε).trans hc),?_⟩
  intro n w hw
  have hh := (div_lt_iff₀ he).mp hc
  have h : (((C:ℝ)+1)*n)^2 ≤ c*(w:ℝ) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hh.le (sq_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw (by positivity))
  exact_mod_cast h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem translated {i z : Index} {r : ℕ} (h : i ∈ box 0 r) : z+i ∈ box z r := by
  rw [mem_box] at h ⊢
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at h ⊢
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem copy_filter {α : Type} (I : Finset α) (p : α → Prop) {u v : DecidablePred p}
    {M : ℕ} (h : (@Finset.filter α p u I).card ≤ M) :
    (@Finset.filter α p v I).card ≤ M := by
  rw [Subsingleton.elim v u]
  exact h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 230000 in
theorem Escapes.sparse (hs : Escapes S) (hr : S.Real k)
    (hl : ∀ n, Nonempty (Ledger (S.fam n))) : SecantSparse S := by
  intro D G B P A ν d b M C ε he
  obtain ⟨c,hc,hc'⟩ := budget_coeff C ε he
  obtain ⟨H,N,_,h⟩ := Transfer.rows (RC.Net.Pad (Fin d)) (k+1) c M b (Nat.succ_pos _) hc
  filter_upwards [((hs A.K H).and (eventually_ge_atTop N)).filter_mono U_le] with r hr'
  intro w W I g q hI hkeep hm hq hw
  by_contra! hd
  obtain ⟨n,avoid,inj,loc,exactly⟩ :=
    (hr'.1.and ((A.labels_exact w).and (A.locations_exact w))).exists
  obtain ⟨L⟩ := hl n
  let f := A.source w n
  let l (e : A.marks w) := L.id (A.orig w n e)
  have cap : Green69.AtMostOnLine (k+1) (I.image f) := by
    have sub : I.image f ⊆ (S.fam n).points.image xy := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact A.original_label w i n
    exact fun J hj => cap_of_bound (hr n).cap J (hj.trans sub)
  have lineinj : Function.Injective l := fun e t eq => loc
    (L.distinct (A.original_site w e n) (A.original_site w t n) eq)
  have matchRows (e : A.marks w) (_ : e ∈ W) (j : Fin 3) :
      L.p (l e) j = f (A.role w e j) :=
    (L.chosen _ (A.original_site w e n) j).trans ((exactly e).2 j)
  have num : r ≤ (C+1)*r := Nat.le_mul_of_pos_left _ (Nat.succ_pos C)
  have hp : I.card ≤ (C+1)*r := hI.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
  obtain ⟨Q,iq,dq,U,_,wgt,van⟩ := h (A.role w) f L.p l g q (hr'.2.trans num)
    hp (hc' _ _ hd) cap inj lineinj hkeep matchRows
    (fun e _ => by
      have hn := L.rows _ (mem_image_of_mem _ (A.original_site w e n))
      exact ⟨hn.1,fun j => (hn.2.1 j).2,hn.2.2⟩) (fun x => copy_filter I (fun i => g i = x) (hm x)) hq hw
  have ct : U.card ≤ tally (S.patch n) (B.base n) (A.K*r) Q := by
    unfold tally
    refine card_le_card_of_injOn (A.orig w n) ?_ loc.injOn
    intro e ee
    refine mem_filter.mpr ⟨A.original_site w e n,?_,?_⟩
    · rw [←(exactly e).1]
      have hh := mem_nodes.mp (A.mem_marks.mp e.property).1
      change e.val.val ∈ box 0 (A.K*r) at hh
      exact translated (z := B.base n) hh
    intro j
    rw [←L.chosen _ (A.original_site w e n) j]
    exact van e ee j
  exact (avoid _ _ iq dq).not_ge ((Nat.pow_le_pow_left num 2).trans
    (wgt.trans (Nat.mul_le_mul_left _ ct)))
end OrchardTriple.FiniteRank
end
end
section
section SourceCapture
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Arrays
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] {J : Type*} [Finite J]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_sub {α : Type*} [Fintype α] {p q : α → Prop} (hp : ∀ x, q x → p x) :
    freq (fun x => p x ∧ ¬q x) = freq p - freq q := by
  unfold freq
  rw [← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  by_cases h : q x
  · simp [gate,h,hp _ h]
  · simp [gate,h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem capture (A : J → ℕ → Mask Ω) (h : ∀ i j k, j ≤ k → ∀ n x, A i k n x → A i j n x)
    (Q : ℕ → ℕ → Prop) (hQ : ∀ j, ∀ᶠ n in U, Q j n) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ (∀ᶠ n in U, Q (ν n) n) ∧
      ∀ i, Typical (fun r : Root Ω => (∀ j, ∀ᶠ n in U, A i j n (r n)) →
        ∀ᶠ n in U, A i (ν n) n (r n)) := by
  let c (i : J) (j : ℕ) := limit (fun n => freq (A i j n))
  have hc (i : J) (j : ℕ) : Tendsto (fun n => freq (A i j n)) U (𝓝 (c i j)) :=
    limit_nonneg (fun _ => freq_nonneg _) (fun _ => freq_le _)
  let m (i : J) := ⨅ j, c i j
  have hb (i : J) : BddBelow (Set.range (c i)) := ⟨0,by
    rintro _ ⟨j,rfl⟩
    exact ge_of_tendsto' (hc _ _) (fun _ => freq_nonneg _)⟩
  have hg (j : ℕ) : ∀ᶠ n in U, Q j n ∧ ∀ i, m i - dyad j < freq (A i j n) := by
    refine (hQ j).and (eventually_all.mpr fun i => ?_)
    exact (hc i j).eventually (lt_mem_nhds
      ((sub_lt_self _ (dyad_pos j)).trans_le (ciInf_le (hb i) j)))
  obtain ⟨ν,hν,hν'⟩ := slow _ hg
  refine ⟨ν,hν,hν'.mono fun _ hn => (hn _ le_rfl).1,?_⟩
  intro i ε he
  obtain ⟨j,hj⟩ := exists_lt_of_ciInf_lt
    (show (⨅ j, c i j) < m i + ε/3 from lt_add_of_pos_right _ (by positivity))
  refine ⟨fun n x => A i j n x ∧ ¬ A i (ν n) n x,?_,?_⟩
  · filter_upwards [hν',hν.eventually (eventually_ge_atTop j),
      (hc i j).eventually (gt_mem_nhds hj),
      (dyad_zero.comp hν).eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))]
      with n hn hj' ht hd
    rw [freq_sub (h i j _ hj' n)]
    change dyad (ν n) < ε/3 at hd
    linarith [(hn _ le_rfl).2 i]
  · intro r hr hr'
    exact (hr.and (hr' j)).mono fun _ hn => by_contra fun h => hn.1 ⟨hn.2,h⟩
end Arrays
end OrchardTriple.FiniteRank
end
end SourceCapture
section SourceTag
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Row (d : ℕ) := (Fin d → ℝ) →ₗ[ℝ] ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Space (d : ℕ) := Submodule ℝ (Fin d → ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def MaximalList (G : Schedule D.tests) (d : ℕ) : Prop :=
  ¬∃ C : Rooted S, ∃ u : C.Decoration (d+1), ListData G C u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Block (D : S.Data) (v : B.Decoration d) (f : Row d) (H : Space d) : Prop :=
  (∀ l, B.live D l → f (v l) = 0 ∨ f (v l) = 1) ∧
  (∀ p, B.chosen D p → ∀ i j, f (v (B.atRole p i)) = f (v (B.atRole p j))) ∧
  (∃ p, B.chosen D p ∧ f (v (B.atRole p 0)) = 1) ∧
  (∀ l, B.live D l → f (v l) = 1 → v l ∈ H)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure MinimalBlock (G : Schedule D.tests) (v : B.Decoration d) (f : Row d)
    (H : Space d) : Prop where
  data : ListData G B v
  maximal : MaximalList G d
  block : Block D v f H
  least : ∀ (C : Rooted S) (u : C.Decoration d) (g : Row d) (W : Space d),
    ListData G C u → Block D u g W → Module.finrank ℝ H ≤ Module.finrank ℝ W
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem maximal_list (G : Schedule D.tests) :
    ∃ d : ℕ, ∃ B : Rooted S, ∃ v : B.Decoration d, ListData G B v ∧ MaximalList G d := by
  obtain ⟨m,hm⟩ := Sweep.uniform_dimension G
  let A := fun n => ∃ B : Rooted S, ∃ v : B.Decoration n, ListData G B v
  have hmax {n} (h : A n) : n ≤ m := by
    obtain ⟨_,v,hv⟩ := h
    exact hm hv.root.rich v hv.regular hv.redraws hv.spans
  obtain ⟨B,hB⟩ := first_list G
  have h₂ : A 2 := ⟨B,_,hB⟩
  let V := (range (m+1)).filter A
  have hh (n) : n ∈ V ↔ A n := ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmax h)),h⟩⟩
  have hv : V.Nonempty := ⟨2,(hh _).mpr h₂⟩
  let d := V.max' hv
  obtain ⟨B,v,h⟩ := (hh d).mp (Finset.max'_mem _ _)
  exact ⟨d,B,v,h,fun he =>
    (Nat.lt_succ_self d).not_ge (Finset.le_max' _ _ ((hh _).mpr he))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem minimal_block (G : Schedule D.tests) :
    ∃ d : ℕ, ∃ B : Rooted S, ∃ v : B.Decoration d, ∃ f : Row d, ∃ H : Space d,
      MinimalBlock G v f H := by
  obtain ⟨d,B,v,h,hm⟩ := maximal_list G
  let R (b : ℕ) := ∃ (C : Rooted S) (u : C.Decoration d) (g : Row d) (W : Space d),
      ListData G C u ∧ Block D u g W ∧ Module.finrank ℝ W = b
  have hR : ∃ b, R b := by
    obtain ⟨j,hj⟩ := h.one
    let f : Row d := LinearMap.proj j
    have hu (p) (hp : B.chosen D p) (i) : f (v (B.atRole p i)) = 1 :=
      hj _ (h.root.rich.good.chosen_live hp _)
    have h₀ := h.root.chosen
    exact ⟨_,B,v,f,⊤,h,⟨fun l hl => Or.inr (hj _ hl),
      fun p hp i j => (hu p hp i).trans (hu p hp j).symm,
      ⟨B.center,h₀,hu _ h₀ _⟩,fun _ _ _ => Submodule.mem_top⟩,rfl⟩
  obtain ⟨C,u,g,W,hc,hb,hw⟩ := Nat.find_spec hR
  refine ⟨d,C,u,g,W,hc,hm,hb,?_⟩
  intro B' w f H hd ht
  rw [hw]
  exact Nat.find_min' hR ⟨B',w,f,H,hd,ht,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MaximalList.linear (hm : MaximalList G d) (h : ListData G B v)
    {g : B.Carrier → ℝ} (hg : B.Measured D (extended v g))
    (hr : ∀ p : B.Node, B.chosen D p → detTest (B.slope ∘ B.atRole p)
      (g ∘ B.atRole p) = 0) :
    ∃ f : Row d, ∀ l, B.live D l → g l = f (v l) := by
  have he : ∃ θ : Fin d → ℝ, ∀ l, B.live D l → g l = ∑ j, v l j * θ j := by
    by_contra ht
    exact hm ⟨B,extended v g,h.root,hg,extendedRedraws h.redraws hr,extended_spans h.spans ht,
      extended_preserves h.one,extended_preserves h.slope⟩
  obtain ⟨θ,hθ⟩ := he
  refine ⟨{ toFun := fun x => ∑ j, x j * θ j
            map_add' := by intro x y; simp [add_mul,sum_add_distrib]
            map_smul' := by intro r x; simp [mul_sum,mul_assoc] },hθ⟩
end OrchardTriple.FiniteRank
end
end SourceTag
section SourceAtomLaw
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem row_redraw (h : B.Redraws D v) (f : Row d) (p : B.Node) (hp : B.chosen D p) :
    detTest (B.slope ∘ B.atRole p) (f ∘ v ∘ B.atRole p) = 0 := by
  let u := B.slope ∘ B.atRole p
  funext i
  have he : (u 1 - u i) • v (B.atRole p 0) + (u i - u 0) • v (B.atRole p 1) +
      (u 0 - u 1) • v (B.atRole p i) = 0 := by
    funext j
    exact congrFun (h p hp j) i
  have h' := congrArg f he
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero] at h'
  exact h'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Cut.row_finite (T : Cut P G) (w : View) (h : B.Redraws D v) (f : Row d) :
    (fun l : T.keep w => f (v l.val)) ∈ redrawings (T.role w) (T.m w) := by
  rw [redraw_iff]
  intro e
  exact row_redraw h f e.val (T.mem_marks.mp e.property).2.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Binary (D : S.Data) (g : B.Carrier → ℝ) :=
  ∀ l, B.live D l → g l = 0 ∨ g l = 1
variable {g : B.Carrier → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bit_rigid {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (h : |x-y| < 1) :
    x = y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | norm_num at h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Regular.repeat_bits (h : Regular T v ν)
    (hg : B.Measured D (Rooted.extended v g)) (hb : Binary D g)
    {p : B.Node} (hp : B.chosen D p) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in U, ∃ E : Finset B.Node,
      γ * (n:ℝ)^2 ≤ E.card ∧ ∀ b ∈ E,
        b ∈ T.marks (rootView ν n) ∧ ∀ i, g (B.atRole b i) = g (B.atRole p i) := by
  let O : Set (Fin 3 → Feature (d+1)) :=
    {x | ∀ i, |(x i).1 0 - g (B.atRole p i)| < 1}
  have ho : IsOpen O := by
    unfold O
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hh : P.feature (Rooted.extended v g) ∘ B.atRole p ∈ O := by
    intro i
    change |g (B.atRole p i) - g (B.atRole p i)| < 1
    simp
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨γ,hγ,he⟩ := T.recurrent (h.survey.mono U_le) Z (P.measured hg) hp ho hh
  refine ⟨γ,hγ,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨E,hc,hE⟩ := hn
  refine ⟨E,hc,fun b hu => ⟨(hE b hu).1,fun i => ?_⟩⟩
  have hch := (T.mem_marks.mp (hE b hu).1).2.1
  exact bit_rigid (hb _ (P.good.chosen_live hch i)) (hb _ (P.good.chosen_live hp i))
    ((hE b hu).2 i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Regular.keep_count (h : Regular T v ν) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ n in U,
      Fintype.card ↥(T.keep (rootView ν n)) ≤ M*n := by
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨C,hC,hc⟩ := (h.survey.mono U_le).count Z T.K
  obtain ⟨M,hM⟩ := exists_nat_gt C
  refine ⟨M,Nat.cast_pos.mp (hC.trans hM),?_⟩
  filter_upwards [hc] with n hn
  rw [Fintype.card_coe]
  apply le_trans (card_le_card (filter_subset _ _))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact hn.trans (mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scale_quadratic {γ : ℝ} (hγ : 0 < γ) {M : ℕ} (hm : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε*((M*n:ℕ):ℝ)^2 = γ*(n:ℝ)^2 := by
  refine ⟨γ/(M:ℝ)^2,by positivity,fun n => ?_⟩
  rw [Nat.cast_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem grow_multiple {M : ℕ} (hm : 0 < M) :
    Tendsto (fun n => M*n) U atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) (tendsto_id.mono_left U_le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Regular.no_isolated (h : Regular T v ν) (hS : Setting S k)
    (hg : B.Measured D (Rooted.extended v g)) (hb : Binary D g)
    {p : B.Node} (hp : B.chosen D p) (j : Fin 3) (f : Row d)
    (hf : ∀ b, B.chosen D b → (∀ i, g (B.atRole b i) = g (B.atRole p i)) →
      f (v (B.atRole b j)) = 0 ∧ ∀ i, i ≠ j → f (v (B.atRole b i)) ≠ 0) : False := by
  obtain ⟨γ,hγ,he⟩ := h.repeat_bits hg hb hp
  obtain ⟨M,hm,hc⟩ := h.keep_count
  obtain ⟨ε,hε,hε'⟩ := scale_quadratic hγ hm
  obtain ⟨n,hs,hh,hn,⟨R,hR⟩,E,hE,hE'⟩ :=
    ((grow_multiple hm).eventually (Infinity.one_role k hε) |>.and
      (hc.and (h.rigid.and ((hS.models h).and he)))).exists
  let w := rootView ν n
  let U' := (univ : Finset ↥(T.marks w)).filter (fun b => b.val ∈ E)
  have ha : E.card ≤ U'.card := by
    have hsub : E ⊆ U'.image Subtype.val := fun e he =>
      mem_image.mpr ⟨⟨e,(hE' _ he).1⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
    exact (card_le_card hsub).trans card_image_le
  have hu := hs U' _ _ _ _ j hh hR hn.frame.transverse
    (T.row_finite w h.list.redraws f) (by
      intro b hb'
      exact hf _ (T.mem_marks.mp b.property).2.1 (hE' _ (mem_filter.mp hb').2).2)
  rw [hε'] at hu
  exact hu.not_ge (hE.trans (Nat.cast_le.mpr ha))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem row_constant {u y : Fin 3 → ℝ} (ht : Function.Injective u)
    (hy : detTest u y = 0) {i j : Fin 3} (hi : i ≠ j) (he : y i = y j) (b : Fin 3) :
    y b = y i := by
  let t (r : Fin 3) := (u r-u 0)/(u 1-u 0)
  have hc : u 0 ≠ u 1 := ht.ne (by decide)
  have hn : t i ≠ t j := by
    intro h
    exact hi (ht (sub_left_inj.mp ((div_left_inj' (sub_ne_zero.mpr hc.symm)).mp h)))
  have hh (r) : y r = y 0 + t r*(y 1-y 0) := detTest_join hy hc r
  have hz : y 1 - y 0 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [mul_zero]
    linarith only [hh i,hh j,he]
  rw [hh b,hh i,hz,mul_zero,mul_zero]

end OrchardTriple.FiniteRank
end
end SourceAtomLaw
end
end
