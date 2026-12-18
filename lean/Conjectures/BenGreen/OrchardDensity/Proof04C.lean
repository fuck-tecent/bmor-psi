import Conjectures.BenGreen.OrchardDensity.Proof04B

noncomputable section
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Within (B : Finset P) (T : Finset Line) (p : Marks) :=
  T.filter fun l => ∀ i, p l i ∈ B
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Strikes (T : Finset Line) (p : Marks) (B : Finset P) :=
  T.filter fun l => ∃ i, p l i ∈ B
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Core (n R : ℕ) (B : Finset P) (W : Finset Line) (p : Marks) : Prop where
  good : Marked B W p
  count : n^2 ≤ R*W.card
  size : n ≤ R*B.card
  cost : ∀ D ⊆ B, n*D.card ≤ R*(Strikes W p D).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cut (B D : Finset P) (T : Finset Line) (p : Marks) :
    (Strikes (Within B T p) p D).card + (Within (B \ D) T p).card =
      (Within B T p).card := by
  have e : Within (B \ D) T p =
      (Within B T p).filter fun l => ¬ ∃ i, p l i ∈ D := by
    ext l
    simp only [Within,mem_filter,mem_sdiff,forall_and,not_exists]
    tauto
  rw [e]
  exact card_filter_add_card_filter_not ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem core (o : Marked A T p) (pos : 0 < A.card) (mass : A.card^2 ≤ C*T.card) :
    ∃ B ⊆ A, ∃ W ⊆ T, Core A.card (2*C) B W p := by
  let cost (D : Finset P) : ℤ := ↑(2*C*(Within D T p).card)-↑(A.card*D.card)
  obtain ⟨B,b,top⟩ := A.powerset.exists_max_image cost (powerset_nonempty A)
  have ba := mem_powerset.mp b
  have all : Within A T p = T := Subset.antisymm (filter_subset ..)
    (fun l a => mem_filter.mpr ⟨a,fun i => ((o l a).2.1 i).1⟩)
  have h := top A (mem_powerset.mpr Subset.rfl)
  unfold cost at h
  rw [all,show 2*C*T.card = 2*(C*T.card) by ring] at h
  have den : A.card^2 ≤ 2*C*(Within B T p).card := by
    rw [sq] at mass ⊢
    omega
  have sub : Within B T p ⊆ T := filter_subset ..
  have good : Marked B (Within B T p) p := by
    intro l a
    obtain ⟨inj,u,e⟩ := o l (sub a)
    exact ⟨inj,fun i => ⟨(mem_filter.mp a).2 i,(u i).2⟩,e⟩
  refine ⟨B,ba,_,sub,good,den,?_,?_⟩
  · have m := role_count good (Subset.refl _) 0
    have c := card_le_card ((role_sub good (Subset.refl _) 0).trans ba)
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [←sq,mul_assoc,mul_comm B.card]
    exact den.trans (Nat.mul_le_mul_left _ (m.trans (Nat.mul_le_mul_right _ c)))
  intro D db
  have cutCost := top (B \ D) (mem_powerset.mpr (Subset.trans sdiff_subset ba))
  unfold cost at cutCost
  have d := congrArg (A.card * ·) (card_sdiff_add_card_eq_card db)
  have e := congrArg (2*C * ·) (cut B D T p)
  rw [mul_add] at d e
  omega
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Loaded (A : Finset P) (T : Finset Line) (M : ℕ) :=
  ∃ G : Curve, Irreducible G ∧ G.totalDegree = 3 ∧
    ∃ U ⊆ T, A.card^2 ≤ M*U.card ∧ ∀ l ∈ U, Contains A G l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Core.touch (c : Core A.card R B W p) (fail : ¬ avoids B B.card K d) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∃ U ⊆ W, A.card^2 ≤ R^2*K*U.card ∧ ∀ l ∈ U, Meets B F l := by
  unfold avoids at fail
  push Not at fail
  obtain ⟨F,nz,fd,m⟩ := fail
  let V := B.filter fun q => value F q = 0
  have cost := c.cost V (filter_subset ..)
  refine ⟨F,nz,fd,Strikes W p V,filter_subset ..,?_,?_⟩
  · calc
      _ = A.card*A.card := sq _
      _ ≤ A.card*(R*B.card) := Nat.mul_le_mul_left _ c.size
      _ ≤ A.card*(R*(K*V.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m.le)
      _ = R*K*(A.card*V.card) := by ring
      _ ≤ R*K*(R*(Strikes W p V).card) := Nat.mul_le_mul_left _ cost
      _ = _ := by ring
  intro l e
  obtain ⟨h,i,a⟩ := mem_filter.mp e
  exact ⟨p l i,(mem_filter.mp a).1,((c.good l h).2.1 i).2,(mem_filter.mp a).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem altChoices (k C K d : ℕ) (kp : 0 < k) (cp : 0 < C) (Kp : 0 < K) :
    ∃ M N : ℕ, 0 < M ∧ ∀ {A : Finset P} {T : Finset Line} {p : Marks},
      N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p → A.card^2 ≤ C*T.card →
      Loaded A T M ∨ ∃ B ⊆ A, ∃ W ⊆ T, Core A.card (2*C) B W p ∧ avoids B B.card K d := by
  let R := (2*C)^2*K
  have rp : 0 < R := by unfold R; positivity
  obtain ⟨N,force⟩ := component k R d kp rp
  refine ⟨R*(2*(d+1)),N+1,by positivity,?_⟩
  intro A T p big cap o mass
  obtain ⟨B,ba,W,wt,c⟩ := core o (by omega) mass
  by_cases av : avoids B B.card K d
  · exact Or.inr ⟨B,ba,W,wt,c,av⟩
  obtain ⟨F,nz,fd,U,u,a,hit⟩ := c.touch av
  have ut := u.trans wt
  have ou : Marked A U p := fun l e => o _ (ut e)
  have hit' : ∀ l ∈ U, Meets A F l := by
    intro l e
    obtain ⟨x,b,h,g⟩ := hit l e
    exact ⟨x,ba b,h,g⟩
  obtain ⟨G,_,i,j,V,v,b,h⟩ := force (by omega) cap ou nz fd hit' a
  refine Or.inl ⟨G,i,j,V,v.trans ut,?_,h⟩
  rw [mul_assoc]
  exact a.trans (Nat.mul_le_mul_left R
    (b.trans (Nat.mul_le_mul_right _ (by omega : 2*d ≤ 2*(d+1)))))
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots
open Finset Green69 OMA.R_Green69_green_69_R5
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem from_table {A B C D : Finset (ℝ × ℝ)}
    {T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
    (ba : B ⊆ A) (ca : C ⊆ A) (da : D ⊆ A)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (sub : T ⊆ B ×ˢ (C ×ˢ D))
    (col : ∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1])
    (uniq : ∀ a b c₁ c₂, (a,b,c₁) ∈ T → (a,b,c₂) ∈ T → c₁ = c₂) :
    T.card ≤ numPairsWithThird A := by
  change T.card ≤ (rich A).card
  apply card_le_card_of_injOn (fun t => (t.1,t.2.1))
  · rintro ⟨x,y,z⟩ h
    have ⟨hx, hy, hz⟩ := (show x ∈ B ∧ y ∈ C ∧ z ∈ D by
      simpa using sub h)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ba hx, ca hy⟩,
      (show x ≠ y from fun e => disjoint_left.mp bc hx (e.symm ▸ hy)), z, da hz,
      (show z ≠ x from fun e => disjoint_left.mp bd hx (e ▸ hz)),
      (show z ≠ y from fun e => disjoint_left.mp cd hy (e ▸ hz)), col _ h⟩
  · rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' e
    change (x,y) = (x',y') at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [uniq x y z z' h h']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem high_of_green (h : Green69.Goal) : H3 := by
  intro k _ γ c₃ c₄ η hg _ _ _
  obtain ⟨c,hc,g⟩ := h k γ hg
  refine ⟨c,hc,0,?_⟩
  intro A B C D T _ cap ba ca da bc bd cd sub many col uniq _ _
  dsimp only
  intro _ _ _ _
  exact g A cap (many.trans (Nat.cast_le.mpr (from_table ba ca da bc bd cd sub col uniq)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem low_of_green (h : Green69.Goal) : H4 := by
  intro k _ γ c₃ c₄ hg _ _
  obtain ⟨c,hc,g⟩ := h k γ hg
  refine ⟨1,one_pos,c,hc,0,?_⟩
  intro A B C D T _ cap ba ca da bc bd cd sub many col uniq _ _
  dsimp only
  intro _ _ _ _ _
  exact g A cap (many.trans (Nat.cast_le.mpr (from_table ba ca da bc bd cd sub col uniq)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exact_split : (Green69.Goal) ↔ H3 ∧ H4 :=
  ⟨fun h => ⟨high_of_green h, low_of_green h⟩, fun hs =>
    OMA.R_Green69_green_69_R5.main OMA.TripartiteSolution OMA.MomentsSolution hs.1 hs.2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem joint (high : H3) : H4 ↔
    (Green69.Goal) ∧ (Erdos101.Goal) := by
  constructor
  · intro low
    have g := exact_split.mpr ⟨high,low⟩
    exact ⟨g, green_implies_erdos g⟩
  · exact fun h => low_of_green h.1
end OrchardRoots
end
section
namespace OrchardRoots.Energy
open Finset Green69 LatinTable
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem high_energy_of_joins (joins : OMA.R_Green69_green_69_R1_H2_R1.H2)
    (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset Pt) (L : Table),
      N ≤ A.card → Planar A k L → δ * (A.card : ℝ)^5 ≤ L.energy →
      ∃ B ⊆ A, c * A.card ≤ B.card ∧ OnCubic B := by
  have hp : 0 < k := by omega
  obtain ⟨m,_,get⟩ := joins k hk
  obtain ⟨c,hc,M,finish⟩ := get (scale δ k m) (scale_pos hδ hp m)
  obtain ⟨N,hN⟩ := exists_nat_gt ((m : ℝ)*k / (δ/4))
  refine ⟨c,hc,max (max N M) 1,?_⟩
  intro A L hn planar energy
  have hnm := (le_max_left ..).trans hn
  have hn' : 0 < A.card := (le_max_right ..).trans hn
  have large : (m : ℝ) * k ≤ δ/4 * A.card := by
    rw [mul_comm (δ/4),← div_le_iff₀ (by positivity : 0 < δ/4)]
    exact hN.le.trans (Nat.cast_le.mpr ((le_max_left ..).trans hnm))
  obtain ⟨R,F,hF,hr,pack⟩ := many_joins planar hδ hp m hn' large energy
  have hscale := scale_pos hδ hp m
  have hpos : 0 < (R.card : ℝ) := lt_of_lt_of_le (by positivity) hr
  obtain ⟨T,p,marks,D,dt,hd,G,hg,moves,sep⟩ :=
    pack.to_lines planar (card_pos.mp (by exact_mod_cast hpos))
  rw [← hd] at hr
  exact finish A T p ((le_max_right ..).trans hnm) planar.cap marks D dt hr 1 G
    (hg.trans hF).symm.le moves sep
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem r5_high_of_joins (joins : OMA.R_Green69_green_69_R1_H2_R1.H2) :
    OMA.R_Green69_green_69_R5.H3 := by
  intro k hk γ c₃ c₄ η _ _ _ hη
  obtain ⟨c,hc,N,finish⟩ := high_energy_of_joins joins k hk η hη
  refine ⟨c,hc,N,?_⟩
  intro A X Y Z T hn cap x y z xy xz yz sub _ col f g j
  dsimp only
  intro _ _ energy _
  let L : Table := ⟨X,Y,Z,T,sub,f,g,j⟩
  refine finish A L hn ⟨cap,x,y,z,xy,xz,yz,col⟩ ?_
  unfold LatinTable.energy weight transitions link rows
  dsimp only [L]
  convert energy using 1
  congr! 20
end OrchardRoots.Energy
end
section
namespace OrchardRoots
open Finset Green69
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem both_of_pairing
    (sparse : OMA.R_Green69_green_69_R1_H2_R1.H1)
    (joins : OMA.R_Green69_green_69_R1_H2_R1.H2) :
    (Green69.Goal) ∧ (Erdos101.Goal) := by
  have g := OMA.R_Green69_green_69_R1.main OMA.CaseTwoSolution
    (OMA.R_Green69_green_69_R1_H2_R1.main sparse joins)
  exact ⟨g,green_implies_erdos g⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem both_of_low
    (joins : OMA.R_Green69_green_69_R1_H2_R1.H2) :
    OMA.R_Green69_green_69_R5.H4 ↔
      (Green69.Goal) ∧ (Erdos101.Goal) :=
  joint (Energy.r5_high_of_joins joins)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem joins_of_green (h : Green69.Goal) :
    OMA.R_Green69_green_69_R1_H2_R1.H2 := by
  intro k _
  refine ⟨1,by decide,?_⟩
  intro δ hδ
  obtain ⟨c,hc,applyGreen⟩ := h k δ hδ
  refine ⟨c,hc,0,?_⟩
  intro A T p _ cap marks S st many _ _ _ _ _
  apply applyGreen A cap
  apply many.trans
  apply Nat.cast_le.mpr
  change S.card ≤ (rich A).card
  apply card_le_card_of_injOn (fun ℓ => (p ℓ 0,p ℓ 1))
  · intro ℓ hl
    obtain ⟨inj,mem,eq⟩ := marks ℓ (st hl)
    have col : p ℓ 2 ∈ line[ℝ,p ℓ 0,p ℓ 1] := eq.le (mem 2).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem 0).1,(mem 1).1⟩,
      inj.ne (show (0 : Fin 3) ≠ 1 by decide),p ℓ 2,(mem 2).1,
      inj.ne (show (2 : Fin 3) ≠ 0 by decide),inj.ne (show (2 : Fin 3) ≠ 1 by decide),col⟩
  · intro ℓ hl r hr e
    obtain ⟨e₀,e₁⟩ := Prod.mk.inj e
    exact (marks ℓ (st hl)).2.2.trans
      ((show line[ℝ,p ℓ 0,p ℓ 1] = line[ℝ,p r 0,p r 1] by rw [e₀,e₁]).trans
        (marks r (st hr)).2.2.symm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exact_joins_split :
    ((Green69.Goal) ∧ (Erdos101.Goal)) ↔
      (OMA.R_Green69_green_69_R1_H2_R1.H2 ∧ OMA.R_Green69_green_69_R5.H4) :=
  ⟨fun h => ⟨joins_of_green h.1,low_of_green h.1⟩,
   fun h => (both_of_low h.1).mp h.2⟩
end OrchardRoots
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Strong (k : ℕ) :=
  ∀ C : ℕ, 0 < C → ∃ M N : ℕ, 0 < M ∧ ∀ {A : Finset P} {T : Finset Line} {p : Marks},
    N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p → A.card^2 ≤ C*T.card →
    Loaded A T M
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rich_count (o : Marked A T p) : T.card ≤ Green69.numPairsWithThird A := by
  change T.card ≤ (OrchardRoots.rich A).card
  apply card_le_card_of_injOn fun l => (p l 0,p l 1)
  · intro l a
    obtain ⟨i,m,e⟩ := o l a
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(m 0).1,(m 1).1⟩,
      i.ne (by decide : (0:Fin 3) ≠ 1),p l 2,(m 2).1,i.ne (by decide : (2:Fin 3) ≠ 0),
      i.ne (by decide : (2:Fin 3) ≠ 1),e.le (m 2).2⟩
  intro l a j c e
  exact marked_pair_unique o 0 l a j c (Prod.mk.inj e).1 (Prod.mk.inj e).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma concentrated (h : BoundedCapture k) (C : ℕ) (cp : 0 < C) :
    ∃ K d N : ℕ, 0 < K ∧ ∀ {A : Finset P} {T : Finset Line} {p : Marks},
    N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p → A.card^2 ≤ C*T.card →
    ¬ avoids A A.card K d := by
  have pos : 0 < (C:ℝ) := by exact_mod_cast cp
  obtain ⟨d,c,hc,N,bound⟩ := h (C:ℝ)⁻¹ (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt c⁻¹
  have kp := (inv_pos.mpr hc).trans hK
  refine ⟨K,d,N+1,by exact_mod_cast kp,?_⟩
  intro A T p big cap o mass av
  have many : (C:ℝ)⁻¹ * A.card^2 ≤ (Green69.numPairsWithThird A : ℝ) := by
    rw [inv_mul_le_iff₀ pos]
    exact_mod_cast mass.trans (Nat.mul_le_mul_left C (rich_count o))
  obtain ⟨F,nz,fd,hit⟩ := bound A (by omega) cap many
  have k := av F nz fd
  have e : 1 < (K:ℝ)*c := by rw [← div_lt_iff₀ hc,one_div]; exact hK
  have a : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  apply (lt_mul_of_one_lt_left a e).not_ge
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hit kp.le).trans (by exact_mod_cast k)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem strong_of_weak (kp : 0 < k) (h : BoundedCapture k) : Strong k := by
  intro C cp
  obtain ⟨K,d,N,hk,test⟩ := concentrated h (2*C) (by positivity)
  obtain ⟨M,L,mp,applyAlt⟩ := altChoices k C K d kp cp hk
  refine ⟨M,max L (2*C*N),mp,?_⟩
  intro A T p big cap o mass
  rcases applyAlt (by omega) cap o mass with a|⟨B,ba,W,_,e,av⟩
  · exact a
  have large : N ≤ B.card :=
    Nat.le_of_mul_le_mul_left ((show 2*C*N ≤ A.card by omega).trans e.size) (by positivity)
  exact (test large (fun V u => cap V (u.trans ba)) e.good
    ((Nat.pow_le_pow_left (card_le_card ba) _).trans e.count) av).elim
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Sections
open Finset
open scoped Classical
noncomputable section
open Motion Sweep
variable {A B : Finset P} {T U W : Finset Line} {p : Marks} {k C m n H L R d : ℕ}
  {h u : ℝ} {v : Line → ℝ} {g : P → ℕ} {l j : Line} {q x y : P} {a : ℕ}
  {F G : Curve}
open OrchardRoots.Web OrchardRoots.Cross OrchardRoots.Local
open OMA.R_Green69_green_69_R1_H2_R1
variable {K b : ℕ} {D : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Loaded.points (e : Loaded A T m) (o : Marked A T p) (ap : 0 < A.card) :
    ∃ B ⊆ A, A.card ≤ m*B.card ∧ Green69.OnCubic B := by
  obtain ⟨G,irr,d,U,u,high,g⟩ := e
  refine ⟨role U p 0,role_sub o u _,?_,G,irr.ne_zero,d.le,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ ap
    rw [←sq,mul_assoc]
    exact high.trans (Nat.mul_le_mul_left _ (role_count o u 0))
  intro x a
  obtain ⟨l,h,rfl⟩ := mem_image.mp a
  obtain ⟨s,t⟩ := (o _ (u h)).2.1 0
  exact g l h _ s t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem green_of_strong (h : ∀ k : ℕ, 3 ≤ k → Strong k) :
    Green69.Goal := by
  refine OMA.R_Green69_green_69_R1.main OMA.CaseTwoSolution ?_
  intro k hk δ hd
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨C,cp,many⟩ := reciprocal_budget (δ/(k:ℝ)^2) (by positivity)
  obtain ⟨M,N,mp,get⟩ := h k hk C cp
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  let c := min (M:ℝ)⁻¹ (1/(((N+1 : ℕ) : ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro A cap mass
  by_cases big : N+1 ≤ A.card
  · obtain ⟨T,e,t⟩ := rich_line_bound A k cap
    obtain ⟨p,o⟩ := mark_lines A T e
    have high : δ/(k:ℝ)^2 * (A.card:ℝ)^2 ≤ T.card := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < (k:ℝ)^2)]
      exact mass.trans (by exact_mod_cast t)
    obtain ⟨B,b,x,u⟩ := (get (by omega) cap o (many _ _ high)).points o (by omega)
    exact ⟨B,b,(mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)).trans
      ((inv_mul_le_iff₀ mr).mpr (by exact_mod_cast x)),u⟩
  exact small_set A (N+1) (lt_of_not_ge big) c hc (min_le_right ..)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weak_equivalence :
    (∀ k : ℕ, 3 ≤ k → BoundedCapture k) ↔
      (Green69.Goal) ∧ (Erdos101.Goal) := by
  refine ⟨fun h => ?_,fun g k _ => from_green g.1 k⟩
  have green := green_of_strong fun k hk => strong_of_weak (by omega) (h k hk)
  exact ⟨green,green_implies_erdos green⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem original_lines :
    (Green69.Goal) ↔ ∀ k : ℕ, 3 ≤ k → Strong k :=
  ⟨fun e k h => strong_of_weak (by omega) (from_green e k),green_of_strong⟩
end
end OrchardRoots.Sections
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep Motion Sections
open OMA.R_Green69_green_69_R1_H2_R1
open OrchardRoots.Cross OrchardRoots.Web
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {f : ℕ → Motion.P → ℝ} {t : Motion.Line → ℕ}
  {l j : Motion.Line} {a : Box} {m k n s R K H B C d L : ℕ} {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pair (p : Marks) (l : Motion.Line) := (p l 0,p l 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def anchor (p : Marks) (l : Motion.Line) := p l 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Calendar (A : Finset Motion.P) (T : Finset Motion.Line) (p : Marks) (k n : ℕ)
    (f : ℕ → Motion.P → ℝ) (t : Motion.Line → ℕ) : Prop where
  go : Run A f t (anchor p) (pair p) T k n
  common : ∀ l ∈ T, ∀ x ∈ l, f (t l) x = f (t l) (anchor p l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pair_inj (o : Marked A T p) : Set.InjOn (pair p) (↑T) := by
  intro l a j b e
  exact marked_pair_unique o 0 _ a _ b (Prod.mk.inj e).1 (Prod.mk.inj e).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem make_calendar (cap : Green69.AtMostOnLine k A) (o : Marked A T p) :
    ∃ n f t, Calendar A T p k n f t := by
  obtain ⟨u,inj⟩ := shear A
  obtain ⟨v,hv⟩ := dates o inj
  obtain ⟨r,mono,w⟩ := timeline (T.image v)
  choose! t final correct using fun l (hl : l ∈ T) => w _ (mem_image_of_mem v hl)
  let f := fun i => Sweep.val u (r i)
  have common : ∀ l ∈ T, ∀ x ∈ l, f (t l) x = f (t l) (anchor p l) := by
    intro l hl x hx
    unfold f
    rw [correct _ hl]
    exact hv l hl x hx _ ((o l hl).2.1 0).2
  refine ⟨(T.image v).card,f,t,⟨linear_once Prod.snd (coord u) mono,fiber_cap cap u r,
    final,?_,fun _ _ => rfl,?_⟩,common⟩
  · intro l hl
    exact mem_product.mpr ⟨((o _ hl).2.1 0).1,((o _ hl).2.1 1).1⟩
  intro l hl
  exact common l hl _ ((o l hl).2.1 1).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev key (A : Finset Motion.P) (p : Marks) (f : ℕ → Motion.P → ℝ)
    (t : Motion.Line → ℕ) (m : ℕ) :=
  stamp A f t (anchor p) m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Calendar.member (w : Calendar A T p k n f t) (ht : l ∈ T)
    {x : Motion.P} (hx : x ∈ A) (xl : x ∈ l) (m : ℕ) :
    x ∈ pool A f m n (key A p f t m l) := by
  refine mem_filter.mpr ⟨hx,t l,w.go.ends _ ht,?_⟩
  unfold Sweep.box
  rw [same_level (w.common l ht x xl)]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Calendar.marked (w : Calendar A T p k n f t) (o : Marked A T p)
    (sub : U ⊆ cell T (key A p f t m) a) :
    Marked (pool A f m n a) U p := by
  intro l hl
  obtain ⟨ht,hkey⟩ := mem_filter.mp (sub hl)
  obtain ⟨hi,b,e⟩ := o l ht
  refine ⟨hi,fun i => ⟨?_,(b i).2⟩,e⟩
  rw [←hkey]
  exact w.member ht (b i).1 (b i).2 _
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pull {Z : Type} {a : Z} {u : I → Z} (e : a ∈ T.image u) :
    ∃ i ∈ T, u i = a := mem_image.mp e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma localized {u : I → Finset P} (inj : Set.InjOn p ↑T)
    (good : ∀ i ∈ T, p i ∈ u i ×ˢ u i)
    (low : ∀ i ∈ T, ∀ j ∈ T, u i ≠ u j →
      ∀ W : Finset P, W ⊆ u i → W ⊆ u j → W.card ≤ B) :
    Colored p u id T B := by
  refine ⟨inj,good,?_⟩
  intro a ha b hb ne
  obtain ⟨i,hi,rfl⟩ := pull ha
  obtain ⟨j,hj,rfl⟩ := pull hb
  exact low i hi j hj ne _ inter_subset_left inter_subset_right
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma locate {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P}
    (w : Run A f t x p T k n) (inj : Set.InjOn p ↑T) (X : Box → Finset P)
    (good : ∀ i ∈ T, p i ∈ X (stamp A f t x m i) ×ˢ X (stamp A f t x m i))
    (low : ∀ i ∈ T, ∀ j ∈ T, X (stamp A f t x m i) ≠ X (stamp A f t x m j) →
      ∀ W : Finset P, W ⊆ X (stamp A f t x m i) → W ⊆ X (stamp A f t x m j) → W.card ≤ B)
    (mp : 0 < m) (ma : m ≤ A.card) (rp : 0 < R) (cost : B*(cutoff k R 1)^4 ≤ m)
    (mass : A.card^2 < R*T.card) :
    ∃ i ∈ T, A.card < reach k R * (X (stamp A f t x m i)).card := by
  let b := stamp A f t x m
  let u := fun i => X (b i)
  have few : Few T u b 1 := by
    intro a
    have inc : palette T u b a ⊆ {X a} := by
      intro d hd
      obtain ⟨l,hl,rfl⟩ := pull hd
      exact mem_singleton.mpr (congrArg X (show b l = a from (mem_filter.mp hl).2))
    exact (card_le_card inc).trans_eq (card_singleton _)
  obtain ⟨d,hd,hg⟩ := dense w (localized (u := u) inj good low) mp ma rp cost few mass
  obtain ⟨i,hi,rfl⟩ := pull hd
  exact ⟨i,hi,hg.trans_le (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))⟩
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep Motion Sections
open OMA.R_Green69_green_69_R1_H2_R1
open OrchardRoots.Cross OrchardRoots.Web
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {f : ℕ → Motion.P → ℝ} {t : Motion.Line → ℕ}
  {l j : Motion.Line} {a : Box} {m k n s R K H B C d L : ℕ} {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def trace (A : Finset Motion.P) (F : Curve) :=
  A.filter fun x => value F x = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma trace_bound (i : Irreducible F) (j : Irreducible G)
    (u : F.totalDegree = 3) (v : G.totalDegree = 3)
    (ne : trace A F ≠ trace A G) :
    (trace A F ∩ trace A G).card ≤ 9 := by
  by_contra! huge
  have one : F ∣ G := by
    by_contra bad
    have h : (trace A F ∩ trace A G).card ≤ F.totalDegree * G.totalDegree :=
      bezout i bad (fun _ a => (mem_filter.mp (mem_inter.mp a).1).2)
        (fun _ a => (mem_filter.mp (mem_inter.mp a).2).2)
    rw [u,v] at h
    omega
  have two : G ∣ F := by
    by_contra bad
    have h : (trace A F ∩ trace A G).card ≤ G.totalDegree * F.totalDegree :=
      bezout j bad (fun _ a => (mem_filter.mp (mem_inter.mp a).2).2)
        (fun _ a => (mem_filter.mp (mem_inter.mp a).1).2)
    rw [u,v] at h
    omega
  apply ne
  ext x
  simp only [trace,mem_filter]
  exact and_congr_right' ⟨value_of_dvd one,value_of_dvd two⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def certified (A : Finset Motion.P) (p : Marks) (l : Motion.Line) (F : Curve) :=
  Irreducible F ∧ F.totalDegree = 3 ∧
    pair p l ∈ trace A F ×ˢ trace A F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem one_per_box (w : Calendar A T p k n f t) (o : Marked A T p) (u : U ⊆ T)
    (Y : Box → Curve) (good : ∀ l ∈ U, certified A p l (Y (key A p f t m l)))
    (mp : 0 < m) (ma : m ≤ A.card) (rp : 0 < R) (cost : 9*(cutoff k R 1)^4 ≤ m)
    (mass : A.card^2 < R*U.card) :
    ∃ a ∈ U.image (key A p f t m), Irreducible (Y a) ∧ (Y a).totalDegree = 3 ∧
      A.card < reach k R * (trace A (Y a)).card := by
  have g := pair_inj (show Marked A U p from fun l a => o l (u a))
  obtain ⟨l,hl,large⟩ := locate (w.go.sub u) g (fun a => trace A (Y a))
    (fun i hi => (good _ hi).2.2) (B := 9)
    (fun i hi j hj ne W u v => (card_le_card (subset_inter u v)).trans
      (trace_bound (good _ hi).1 (good _ hj).1 (good _ hi).2.1 (good _ hj).2.1 ne))
    mp ma rp cost mass
  exact ⟨key A p f t m l,mem_image_of_mem _ hl,(good _ hl).1,(good _ hl).2.1,large⟩
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rich_list (h : Separate X B C) (big : B*(2*R)^2 ≤ A.card) (rp : 0 < R)
    (v : ∀ d ∈ C, A.card < R*(A ∩ X d).card) :
    C.card < 2*R := by
  by_contra! many
  obtain ⟨L,l,sz⟩ := exists_subset_card_eq many
  have ne : L.Nonempty := card_pos.mp (sz.symm ▸ (by positivity : 0 < 2*R))
  have high := sum_lt_sum_of_nonempty ne (fun d hd => v d (l hd))
  rw [sum_const,smul_eq_mul,sz,←mul_sum] at high
  have cap := local_sum (h.sub l) (by simp : A.card ≤ 1*A.card)
    (by rwa [sz] : B*L.card^2 ≤ A.card)
  exact high.not_ge ((Nat.mul_le_mul_left _ cap).trans_eq (by ring))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma many_in_one {r : ℕ} (h : Colored p c X T B) (rp : 0 < r)
    (large : B*(2*r)^2 ≤ A.card)
    (mass : A.card^2 ≤ R*T.card)
    (few : 2*R*(missed A T c X r).card ≤ A.card^2)
    (ap : 0 < A.card) :
    ∃ d ∈ T.image c, A.card^2 ≤ (4*R*r) * (part T c d).card := by
  let U := T.filter fun i => A.card < r*(A ∩ X (c i)).card
  have u : U ⊆ T := filter_subset ..
  have split : (missed A T c X r).card + U.card = T.card := by
    simpa only [missed,U,not_le] using
      card_filter_add_card_filter_not (s := T) (p := fun i => r*(A ∩ X (c i)).card ≤ A.card)
  have high : A.card^2 ≤ 2*R*U.card := by
    rw [←split,mul_add] at mass
    rw [mul_assoc 2] at few ⊢
    omega
  have ne : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos ap _).trans_le high))
  have sub := image_mono c u
  have bound : (U.image c).card ≤ 2*r := by
    refine (rich_list (h.sep.sub sub) large rp ?_).le
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp hi).2
  obtain ⟨d,hd,top⟩ := exists_max_image (U.image c) (fun b => (part T c b).card) (ne.image c)
  have atMost : U.card ≤ (2*r) * (part T c d).card := by
    rw [all_parts (g := c) (Subset.refl (U.image c))]
    refine le_trans ?_ (Nat.mul_le_mul_right _ bound)
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun b hb => (card_le_card (filter_subset_filter _ u)).trans (top b hb)
  exact ⟨d,sub hd,high.trans ((Nat.mul_le_mul_left _ atMost).trans_eq (by ring))⟩
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep
variable {P I D J : Type} {A V W : Finset P} {T U E : Finset I} {C : Finset D}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {i : I} {d : D}
    {m k n s R K H B : ℕ}
variable {f : ℕ → P → ℝ} {t : I → ℕ} {x : I → P} {a : Box}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def need (k R B L : ℕ) :=
  max (B*(cutoff k (2*R) L)^4) (B*(2*reach k (2*R))^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def factor (k R : ℕ) := 4*R*reach k (2*R)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem repeated {L : ℕ} (w : Run A f t x p T k n) (h : Colored p c X T B)
    (mp : 0 < m) (ma : m ≤ A.card) (rp : 0 < R) (cost : need k R B L ≤ m)
    (few : Few T c (stamp A f t x m) L) (mass : A.card^2 ≤ R*T.card) :
    ∃ d ∈ T.image c, A.card^2 ≤ factor k R * (part T c d).card := by
  obtain ⟨a,b⟩ := max_le_iff.mp cost
  have z := discard w h mp ma (by positivity : 0 < 2*R) a few
  exact many_in_one h (by unfold reach; positivity : 0 < reach k (2*R))
    (b.trans ma) mass z (mp.trans_le ma)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma part_ok {j : J} : part T g j ⊆ T ∧ ∀ i ∈ part T g j, g i = j :=
  ⟨filter_subset ..,fun _ hi => (mem_filter.mp hi).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma box_repeated (w : Run A f t x p T k n) (inj : Set.InjOn p ↑T)
    (X : Box → Finset P)
    (good : ∀ i ∈ T, p i ∈ X (stamp A f t x m i) ×ˢ X (stamp A f t x m i))
    (low : ∀ i ∈ T, ∀ j ∈ T, X (stamp A f t x m i) ≠ X (stamp A f t x m j) →
      ∀ W : Finset P, W ⊆ X (stamp A f t x m i) → W ⊆ X (stamp A f t x m j) → W.card ≤ B)
    (mp : 0 < m) (ma : m ≤ A.card) (rp : 0 < R) (cost : need k R B 1 ≤ m)
    (mass : A.card^2 ≤ R*T.card) :
    ∃ i ∈ T, ∃ U ⊆ T, A.card^2 ≤ factor k R * U.card ∧
      ∀ j ∈ U, X (stamp A f t x m j) = X (stamp A f t x m i) := by
  let b := stamp A f t x m
  let u := fun i => X (b i)
  have few : Few T u b 1 := by
    intro a
    have inc : palette T u b a ⊆ {X a} := by
      intro d hd
      obtain ⟨l,hl,rfl⟩ := pull hd
      exact mem_singleton.mpr (congrArg X (show b l = a from (mem_filter.mp hl).2))
    exact (card_le_card inc).trans_eq (card_singleton _)
  obtain ⟨d,hd,hg⟩ := repeated w (localized (u := u) inj good low) mp ma rp cost few mass
  obtain ⟨i,hi,rfl⟩ := pull hd
  exact ⟨i,hi,part T u (u i),part_ok.1,hg,part_ok.2⟩
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep Motion Sections
open OMA.R_Green69_green_69_R1_H2_R1
open OrchardRoots.Cross OrchardRoots.Web
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {f : ℕ → Motion.P → ℝ} {t : Motion.Line → ℕ}
  {l j : Motion.Line} {a : Box} {m k n s R K H B C d L : ℕ} {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Calendar.sub (w : Calendar A T p k n f t) (u : U ⊆ T) :
    Calendar A U p k n f t :=
  ⟨w.go.sub u,fun l e => w.common l (u e)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma certified_of_contains (o : Marked A T p) (hl : l ∈ T) (irr : Irreducible F)
    (deg : F.totalDegree = 3) (g : Contains A F l) :
    certified A p l F := by
  have h (i : Fin 3) : p l i ∈ trace A F := by
    obtain ⟨u,v⟩ := (o _ hl).2.1 i
    exact mem_filter.mpr ⟨u,g _ u v⟩
  exact ⟨irr,deg,mem_product.mpr ⟨h 0,h 1⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem global_cubic (w : Calendar A T p k n f t) (o : Marked A T p)
    (Y : Box → Curve)
    (good : ∀ l ∈ T,
      let F := Y (key A p f t m l)
      Irreducible F ∧ F.totalDegree = 3 ∧ Contains A F l)
    (mp : 0 < m) (ma : m ≤ A.card) (rp : 0 < R) (cost : need k R 9 1 ≤ m)
    (mass : A.card^2 ≤ R*T.card) :
    ∃ l ∈ T, ∃ U ⊆ T, A.card^2 ≤ factor k R * U.card ∧
      ∀ j ∈ U, Contains A (Y (key A p f t m l)) j := by
  have ok (l) (h : l ∈ T) := certified_of_contains o h (good _ h).1
    (good _ h).2.1 (good _ h).2.2
  obtain ⟨l,hl,U,ut,mass',same⟩ := box_repeated w.go (pair_inj o) (fun a => trace A (Y a))
    (fun i hi => (ok _ hi).2.2) (B := 9)
    (fun i hi j hj ne W u v => (card_le_card (subset_inter u v)).trans
      (trace_bound (ok _ hi).1 (ok _ hj).1 (ok _ hi).2.1 (ok _ hj).2.1 ne))
    mp ma rp cost mass
  refine ⟨l,hl,U,ut,mass',?_⟩
  intro j hj x hx xl
  have mem : x ∈ trace A (Y (key A p f t m j)) :=
    mem_filter.mpr ⟨hx,(good _ (ut hj)).2.2 x hx xl⟩
  have hjl : trace A (Y (key A p f t m j)) = trace A (Y (key A p f t m l)) := same j hj
  rw [hjl] at mem
  exact (mem_filter.mp mem).2
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep Motion Sections
open OMA.R_Green69_green_69_R1_H2_R1
open OrchardRoots.Cross OrchardRoots.Web
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {f : ℕ → Motion.P → ℝ} {t : Motion.Line → ℕ}
  {l j : Motion.Line} {a : Box} {m k n s R K H B C d L : ℕ} {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Converts (k C d L : ℕ) :=
  ∀ {V : Finset Motion.P} {U : Finset Motion.Line} {p : Marks} {F : Curve},
    L ≤ V.card → Green69.AtMostOnLine k V → Marked V U p →
    F ≠ 0 → F.totalDegree ≤ d → (∀ l ∈ U, Meets V F l) → V.card^2 ≤ C*U.card →
    ∃ G : Curve, G ∣ F ∧ Irreducible G ∧ G.totalDegree = 3 ∧
      ∃ W ⊆ U, U.card ≤ 2*d*W.card ∧ ∀ l ∈ W, Contains V G l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def LocalHit (A : Finset Motion.P) (F : Curve) (d : ℕ) (l : Motion.Line) :=
  F ≠ 0 ∧ F.totalDegree ≤ d ∧ Meets A F l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Passes (A : Finset Motion.P) (F G : Curve) (l : Motion.Line) :=
  G ∣ F ∧ Irreducible G ∧ G.totalDegree = 3 ∧ Contains A G l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pool_large (w : Calendar A T p k n f t) (o : Marked A T p)
    (size : C*L ≤ m)
    (mass : m^2 < C*(cell T (key A p f t m) a).card) :
    L ≤ (pool A f m n a).card := by
  let W := cell T (key A p f t m) a
  have ow := w.marked o (a := a) (m := m) (U := W) Subset.rfl
  have b : W.card ≤ (pool A f m n a).card^2 := by
    refine part_le (pair_inj ow) ?_
    intro l hl
    exact mem_product.mpr ⟨((ow _ hl).2.1 0).1,((ow _ hl).2.1 1).1⟩
  by_contra! sm
  apply mass.not_ge
  have cc := Nat.le_self_pow (by decide : 2 ≠ 0) C
  have le := Nat.mul_le_mul cc (b.trans (Nat.pow_le_pow_left sm.le 2))
  rw [←mul_pow] at le
  exact le.trans (Nat.pow_le_pow_left size 2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cell_factor (limit : Converts k ((3*k+1)^2*C) d L)
    (cap : Green69.AtMostOnLine k A) (w : Calendar A T p k n f t) (o : Marked A T p)
    (mp : 0 < m) (size : C*L ≤ m)
    (a : Box) (F : Curve) (hits : ∀ l ∈ cell T (key A p f t m) a, LocalHit A F d l) :
    ∃ G : Curve, ∃ U ⊆ cell T (key A p f t m) a,
      C*(cell T (key A p f t m) a).card ≤ C*(2*d*U.card)+m^2 ∧
      ∀ l ∈ U, Passes A F G l := by
  let W := cell T (key A p f t m) a
  let V := pool A f m n a
  by_cases sm : C*W.card ≤ m^2
  · exact ⟨0,∅,empty_subset _,sm.trans (Nat.le_add_left ..),by simp⟩
  have high : L ≤ V.card := pool_large w o size (lt_of_not_ge sm)
  have co : Green69.AtMostOnLine k V := fun S s => cap S (s.trans (filter_subset ..))
  have ow : Marked V W p := w.marked o Subset.rfl
  have meet : ∀ l ∈ W, Meets V F l := by
    intro l hl
    obtain ⟨x,hx,xl,e⟩ := (hits _ hl).2.2
    obtain ⟨ht,q⟩ := mem_filter.mp hl
    have z := w.member ht hx xl m
    rw [q] at z
    exact ⟨x,z,xl,e⟩
  have den : V.card^2 ≤ (3*k+1)^2*C*W.card := by
    refine (Nat.pow_le_pow_left (pool_le w.go.lim mp n a) 2).trans ?_
    rw [mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ (le_of_not_ge sm)
  have ne : W.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    (show 0 < C*W.card from (Nat.zero_le _).trans_lt (lt_of_not_ge sm)))
  obtain ⟨l,hl⟩ := ne
  obtain ⟨G,g,dg,eq,U,u,e,b⟩ := limit high co ow (hits _ hl).1 (hits _ hl).2.1 meet den
  refine ⟨G,U,u,(Nat.mul_le_mul_left C e).trans (Nat.le_add_right ..),?_⟩
  intro j hj
  obtain ⟨ht,q⟩ := mem_filter.mp (u hj)
  refine ⟨g,dg,eq,?_⟩
  intro x hx xl
  have z := w.member ht hx xl m
  rw [q] at z
  exact b j hj x z xl
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep Motion Sections
open OMA.R_Green69_green_69_R1_H2_R1
open OrchardRoots.Cross OrchardRoots.Web
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {f : ℕ → Motion.P → ℝ} {t : Motion.Line → ℕ}
  {l j : Motion.Line} {a : Box} {m k n s R K H B C d L : ℕ} {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def expense (R d : ℕ) := 4*R*(d+1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem convert_boxes (limit : Converts k ((3*k+1)^2*(10*R)) d L)
    (cap : Green69.AtMostOnLine k A) (w : Calendar A T p k n f t) (o : Marked A T p)
    (mp : 0 < m) (ma : m ≤ A.card) (size : 10*R*L ≤ m)
    (Y : Box → Curve) (hits : ∀ l ∈ T, LocalHit A (Y (key A p f t m l)) d l)
    (mass : A.card^2 ≤ R*T.card) :
    ∃ G : Box → Curve, ∃ U ⊆ T, A.card^2 ≤ expense R d * U.card ∧
      ∀ l ∈ U, Passes A (Y (key A p f t m l)) (G (key A p f t m l)) l := by
  let v := key A p f t m
  have hit (a : Box) : ∀ l ∈ cell T v a, LocalHit A (Y a) d l := by
    intro l hl
    obtain ⟨ht,rfl⟩ := mem_filter.mp hl
    exact hits _ ht
  choose G S sub cost good using fun a => cell_factor limit cap w o mp size a (Y a) (hit a)
  obtain ⟨U,ut,eq⟩ := each_cell S sub
  refine ⟨G,U,ut,?_,fun l hl => good (v l) l ?_⟩
  · have j := sum_le_sum (s := T.image v) (fun a _ => cost a)
    have w₀ : (T.image v).card * m^2 ≤ 5*A.card^2 := w.go.number mp ma
    have bound : 10*R*T.card ≤ 10*R*(2*d*U.card)+5*A.card^2 := by
      rw [total_in v (Subset.refl T),total_in v ut]
      simp only [←eq,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at j
      exact j.trans (Nat.add_le_add_left w₀ _)
    have small : A.card^2 ≤ 4*R*d*U.card := by
      rw [mul_assoc 10 R,show 10*R*(2*d*U.card) = 5*(4*R*d*U.card) by ring] at bound
      omega
    exact small.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ d)))
  rw [←eq]
  exact mem_filter.mpr ⟨hl,rfl⟩
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep Motion Sections
open OMA.R_Green69_green_69_R1_H2_R1
open OrchardRoots.Cross OrchardRoots.Web
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {f : ℕ → Motion.P → ℝ} {t : Motion.Line → ℕ}
  {l j : Motion.Line} {a : Box} {m k n s R K H B C d L : ℕ} {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def fee (k R d : ℕ) := factor k (expense R d)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma fee_pos (k R d : ℕ) (rp : 0 < R) : 0 < fee k R d := by
  unfold fee factor expense reach
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transfer (k R d : ℕ) (kp : 0 < k) (rp : 0 < R) :
    ∃ M : ℕ, 0 < M ∧
    ∀ {A : Finset Motion.P} {T : Finset Motion.Line} {p : Marks}
      {f : ℕ → Motion.P → ℝ} {t : Motion.Line → ℕ} {m n : ℕ},
      Green69.AtMostOnLine k A → Calendar A T p k n f t → Marked A T p →
      M ≤ m → m ≤ A.card → ∀ Y : Box → Curve,
      (∀ l ∈ T, LocalHit A (Y (key A p f t m l)) d l) →
      A.card^2 ≤ R*T.card →
      ∃ l ∈ T, ∃ G : Curve, G ∣ Y (key A p f t m l) ∧ Irreducible G ∧ G.totalDegree = 3 ∧
        ∃ U ⊆ T, A.card^2 ≤ fee k R d * U.card ∧ ∀ j ∈ U, Contains A G j := by
  obtain ⟨L,limit⟩ := component k ((3*k+1)^2*(10*R)) d kp (by positivity)
  let M := 1+10*R*L+need k (expense R d) 9 1
  refine ⟨M,by unfold M;omega,?_⟩
  intro A T p f t m n cap w o big ma Y hits mass
  have mp : 0 < m := by unfold M at big; omega
  obtain ⟨G,U,ut,den,ok⟩ := convert_boxes (L := L) limit cap w o mp ma
    (by unfold M at big; omega) Y hits mass
  obtain ⟨l,hl,V,vu,c,b⟩ := global_cubic (w.sub ut)
    (fun l a => o l (ut a)) G (fun _ a => (ok _ a).2) mp ma
    (by unfold expense; positivity : 0 < expense R d)
    (by unfold M at big; omega) den
  exact ⟨l,ut hl,G (key A p f t m l),(ok _ hl).1,(ok _ hl).2.1,(ok _ hl).2.2.1,V,
    vu.trans ut,c,b⟩
end
end OrchardRoots.Cascade
end
section
namespace OrchardRoots.Cascade
open Finset
open scoped Classical
noncomputable section
open Sweep Motion Sections
open OMA.R_Green69_green_69_R1_H2_R1
open OrchardRoots.Cross OrchardRoots.Web
variable {A V W : Finset Motion.P} {T U E : Finset Motion.Line} {p : Marks}
  {f : ℕ → Motion.P → ℝ} {t : Motion.Line → ℕ}
  {l j : Motion.Line} {a : Box} {m k n s R K H B C d L : ℕ} {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def BoxTests (k : ℕ) :=
  ∀ C : ℕ, 0 < C → ∃ R d : ℕ, 0 < R ∧ ∀ M : ℕ, ∃ m N : ℕ, M ≤ m ∧
    ∀ {A : Finset Motion.P} {T : Finset Motion.Line} {p : Marks},
      N ≤ A.card → Green69.AtMostOnLine k A → Marked A T p → A.card^2 ≤ C*T.card →
      ∃ n f t, Calendar A T p k n f t ∧ ∃ Y : Box → Curve, ∃ U ⊆ T,
        A.card^2 ≤ R*U.card ∧ ∀ l ∈ U, LocalHit A (Y (key A p f t m l)) d l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma of_strong (s : Strong k) : BoxTests k := by
  intro C cp
  obtain ⟨R,N,rp,h⟩ := s C cp
  refine ⟨R,3,rp,fun M => ⟨M,N,le_rfl,?_⟩⟩
  intro A T p size cap o mass
  obtain ⟨n,f,t,w⟩ := make_calendar cap o
  obtain ⟨F,irr,d,U,u,r,g⟩ := h size cap o mass
  refine ⟨n,f,t,w,fun _ => F,U,u,r,?_⟩
  intro l hl
  obtain ⟨a,b⟩ := (o l (u hl)).2.1 0
  exact ⟨irr.ne_zero,d.le,p l 0,a,b,g l hl _ a b⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma of_box_tests (kp : 0 < k) (s : BoxTests k) : Strong k := by
  intro C cp
  obtain ⟨R,d,rp,localize⟩ := s C cp
  obtain ⟨M,_,use⟩ := transfer k R d kp rp
  obtain ⟨m,N,size,h⟩ := localize M
  refine ⟨fee k R d,max m N,fee_pos k R d rp,?_⟩
  intro A T p big cap o mass
  obtain ⟨n,f,t,w,Y,U,u,den,hits⟩ := h (by omega) cap o mass
  obtain ⟨l,_,G,_,i,d,V,v,load,all⟩ := use cap (w.sub u) (fun _ a => o _ (u a))
    size (by omega) Y hits den
  exact ⟨G,i,d,V,v.trans u,load,all⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_equivalence :
    (Green69.Goal) ↔ ∀ k : ℕ, 3 ≤ k → BoxTests k := by
  rw [original_lines]
  exact ⟨fun a k b => of_strong (a k b),fun a k b => of_box_tests (by omega) (a k b)⟩
end
end OrchardRoots.Cascade
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardRoots.Cascade.Rank
open OrchardRoots.Cascade
variable {P I D J : Type} {A : Finset P} {T U W : Finset I}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {d : D}
    {m n s K H B : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma occupancy (h : Colored p c X T B) (cost : B*(T.image c).card^2 ≤ m) :
    (∑ d ∈ T.image c, (A ∩ X d).card) ≤ A.card + m := by
  refine (occupied_sum (h.sep.restrict A)).trans (Nat.add_le_add ?_ cost)
  apply card_le_card
  intro x hx
  obtain ⟨_,_,hx⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp hx).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma top (h : Colored p c X T B) (v : onBoth p A T) (cost : B*(T.image c).card^2 ≤ m)
    (hH : ∀ d ∈ T.image c, (X d).card ≤ H) : T.card ≤ H*(A.card+m) := by
  have b := occupancy (A := A) h cost
  rw [all_parts (g := c) Subset.rfl]
  refine le_trans ?_ (Nat.mul_le_mul_left H b)
  rw [mul_sum]
  refine sum_le_sum fun d hd => (color_bound h v d).trans ?_
  rw [sq]
  exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (hH d hd))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma weak (h : Colored p c X T B) (v : onBoth p A T)
    (low : s^2*(part T c d).card ≤ m^2) : s*(part T c d).card ≤ m*(A ∩ X d).card := by
  let w := (part T c d).card
  let v' := (A ∩ X d).card
  have q : (s*w)^2 ≤ (m*v')^2 := by
    calc
      _ = s^2*w*w := by ring
      _ ≤ m^2*v'^2 := Nat.mul_le_mul low (color_bound h v d)
      _ = _ := (mul_pow ..).symm
  exact le_of_not_gt fun gt => (Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)).not_ge q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def keep (T : Finset I) (c : I → D) (s m : ℕ) :=
  T.filter fun i => m^2 ≤ s^2*(part T c (c i)).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma few (mp : 0 < m) (lim : T.card ≤ m^2) :
    ((keep T c s m).image c).card ≤ s^2 := by
  let C := (keep T c s m).image c
  have sub : C ⊆ T.image c := image_mono _ (filter_subset ..)
  have tot : ∑ d ∈ C, (part T c d).card ≤ m^2 := by
    apply le_trans (Finset.sum_le_sum_of_subset sub)
    exact (all_parts (T := T) (g := c) Subset.rfl).symm.le.trans lim
  apply Nat.le_of_mul_le_mul_right _ (sq_pos_of_pos mp)
  calc
    _ = ∑ _ ∈ C, m^2 := by simp [C]
    _ ≤ ∑ d ∈ C, s^2*(part T c d).card := by
      apply sum_le_sum
      intro d hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      exact (mem_filter.mp hi).2
    _ ≤ s^2*m^2 := by rw [← mul_sum];exact Nat.mul_le_mul_left _ tot
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma dropped (h : Colored p c X T B) (v : onBoth p A T)
    (cost : B*(T.image c).card^2 ≤ m) (s : ℕ) :
    s*T.card ≤ s*(keep T c s m).card + m*(A.card+m) := by
  have sub : (keep T c s m).image c ⊆ T.image c := image_mono _ (filter_subset ..)
  have hh := occupancy (A := A) h cost
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left m hh) _)
  rw [all_parts (g := c) (T := T) Subset.rfl,all_parts sub,mul_sum,mul_sum,mul_sum,
    ←sum_add_distrib]
  apply sum_le_sum
  intro d _
  by_cases lo : s^2*(part T c d).card ≤ m^2
  · exact (weak h v lo).trans (Nat.le_add_left ..)
  have eq : part T c d ⊆ part (keep T c s m) c d := by
    intro i hi
    obtain ⟨ht,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,he.symm ▸ le_of_not_ge lo⟩,he⟩
  exact (Nat.mul_le_mul_left _ (card_le_card eq)).trans (Nat.le_add_right ..)
end OrchardRoots.Cascade.Rank
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardRoots.Cascade.Rank
open OrchardRoots.Cascade
variable {P I D J : Type} {A : Finset P} {T U W : Finset I}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {d : D}
    {m n s K H B : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Tree (T : Finset I) (p : I → P × P) (key : ℕ → I → J)
    (pool : ℕ → J → Finset P) (n K : ℕ) : Prop where
  contain : ∀ m, 0 < m → m ≤ n → ∀ j, onBoth p (pool m j) (part T (key m) j)
  area : ∀ m, 0 < m → m ≤ n → ∀ j, (part T (key m) j).card ≤ m^2
  total : ∀ m, 0 < m → m ≤ n →
    m * (∑ j ∈ T.image (key m), ((pool m j).card+m)) ≤ K*n^2
  children : ∀ m, 0 < m → 16*m ≤ n → ∀ j,
    ((part T (key (16*m)) j).image (key m)).card ≤ 256
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Local (T : Finset I) (g : I → J) (c : I → D) (s : ℕ) :=
  ∀ j, ((part T g j).image c).card ≤ s^2
variable {key : ℕ → I → J} {pool : ℕ → J → Finset P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma part_mono (v : U ⊆ T) (g : I → J) (j : J) : part U g j ⊆ part T g j :=
  filter_subset_filter _ v
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Tree.sub (y : Tree T p key pool n K) (u : U ⊆ T) : Tree U p key pool n K := by
  refine ⟨fun m a b j i hi => y.contain m a b j i (part_mono u _ _ hi),
    fun m a b j => (card_le_card (part_mono u _ _)).trans (y.area m a b j),?_,?_⟩
  · intro m a b
    exact le_trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (image_mono _ u))) (y.total m a b)
  intro m a b j
  exact (card_le_card (image_mono _ (part_mono u _ _))).trans (y.children m a b j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma parent (y : Tree T p key pool n K) (mp : 0 < m) (out : 16*m ≤ n)
    (few : Local T (key m) c s) (j : J) :
    ((part T (key (16*m)) j).image c).card ≤ 256*s^2 := by
  let Q := part T (key (16*m)) j
  have sub : Q.image c ⊆ (Q.image (key m)).biUnion fun i => (part T (key m) i).image c := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hi,
      mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,rfl⟩)⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have hh := sum_le_sum (s := Q.image (key m)) (fun i _ => few i)
  rw [sum_const,smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (y.children m mp out j))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma gather (f : J → Finset I) (h : ∀ j, f j ⊆ part T g j) :
    ∃ U ⊆ T, ∀ j, part U g j = f j := by
  refine ⟨T.filter fun i => i ∈ f (g i),filter_subset ..,?_⟩
  intro j
  ext i
  constructor
  · intro hi
    obtain ⟨ht,he⟩ := mem_filter.mp hi
    exact he ▸ (mem_filter.mp ht).2
  intro hi
  obtain ⟨ht,he⟩ := mem_filter.mp (h _ hi)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,by rwa [he]⟩,he⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trim (y : Tree T p key pool n K) (h : Colored p c X T B)
    (mp : 0 < m) (mn : m ≤ n)
    (e : ∀ j, B*((part T (key m) j).image c).card^2 ≤ m) (s : ℕ) :
    ∃ U ⊆ T, Local U (key m) c s ∧ s*T.card ≤ s*U.card + K*n^2 := by
  let f (j : J) := keep (part T (key m) j) c s m
  obtain ⟨U,ut,hu⟩ := gather f (fun _ => filter_subset ..)
  refine ⟨U,ut,fun j => ?_,?_⟩
  · rw [hu]
    exact few mp (y.area m mp mn j)
  have line (j : J) : s*(part T (key m) j).card ≤ s*(part U (key m) j).card +
      m*((pool m j).card+m) := by
    rw [hu]
    exact dropped (h.sub (filter_subset ..)) (y.contain m mp mn j) (e j) s
  have hh := sum_le_sum (s := T.image (key m)) (fun j _ => line j)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←all_parts (g := key m) (T := T)
    Subset.rfl,←all_parts (image_mono (key m) ut)] at hh
  exact hh.trans (Nat.add_le_add_left (y.total m mp mn) _)
end OrchardRoots.Cascade.Rank
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardRoots.Cascade.Rank
open OrchardRoots.Cascade
variable {P I D J : Type} {A : Finset P} {T U W : Finset I}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {d : D}
    {m n s K H B : ℕ}
variable {key : ℕ → I → J} {pool : ℕ → J → Finset P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem last (y : Tree T p key pool n K) (h : Colored p c X T B)
    (r : ∀ d ∈ T.image c, (X d).card ≤ H)
    (mp : 0 < m) (mn : m ≤ n) (last : n ≤ 16*m)
    (cost : 65536*B*s^4 ≤ m) (few : Local T (key m) c s) :
    T.card ≤ 16*K*H*n := by
  have point (j : J) : (part T (key m) j).card ≤ H*((pool m j).card+m) := by
    have sub : part T (key m) j ⊆ T := filter_subset ..
    refine top (h.sub sub) (y.contain m mp mn j) ?_ fun _ hd => r _ (image_mono _ sub hd)
    calc
      _ ≤ B*(s^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (few j) 2)
      _ ≤ 65536*B*s^4 := by rw [←pow_mul,mul_assoc];norm_num;omega
      _ ≤ _ := cost
  have q := sum_le_sum (s := T.image (key m)) fun j _ => point j
  rw [←mul_sum,←all_parts (g := key m) Subset.rfl] at q
  apply Nat.le_of_mul_le_mul_left _ mp
  calc
    _ ≤ H*(m*∑ j ∈ T.image (key m), ((pool m j).card+m)) :=
      (Nat.mul_le_mul_left _ q).trans_eq (mul_left_comm ..)
    _ ≤ H*(K*n^2) := Nat.mul_le_mul_left _ (y.total m mp mn)
    _ ≤ H*(K*(n*(16*m))) := by rw [sq];gcongr
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem run {T : Finset I} {m s : ℕ} (y : Tree T p key pool n K) (h : Colored p c X T B)
    (r : ∀ d ∈ T.image c, (X d).card ≤ H)
    (mp : 0 < m) (mn : m ≤ n)
    (cost : 65536*B*s^4 ≤ m) (few : Local T (key m) c s) :
    s*T.card ≤ K*n^2 + s*(16*K*H*n) := by
  by_cases out : 16*m ≤ n
  · have new (j : J) : B*((part T (key (16*m)) j).image c).card^2 ≤ 16*m := by
      exact ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (parent y mp out few j) 2)).trans_eq
        (by ring : B*(256*s^2)^2 = 65536*B*s^4)).trans (by omega)
    obtain ⟨U,ut,uf,hu⟩ := trim y h (by positivity) out new (2*s)
    have b : 65536*B*(2*s)^4 ≤ 16*m :=
      (show 65536*B*(2*s)^4 = 16*(65536*B*s^4) by ring).le.trans (Nat.mul_le_mul_left 16 cost)
    have recBound := run (y.sub ut) (h.sub ut) (fun _ hd => r _ (image_mono c ut hd))
      (by positivity : 0 < 16*m) out b uf
    rw [mul_assoc 2 s,mul_assoc 2 s] at hu
    rw [mul_assoc 2 s,mul_assoc 2 s] at recBound
    omega
  exact (Nat.mul_le_mul_left s (last y h r mp mn (le_of_not_ge out) cost few)).trans
    (Nat.le_add_left ..)
termination_by n-m
decreasing_by omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dispersed (y : Tree T p key pool n K) (h : Colored p c X T B)
    (r : ∀ d ∈ T.image c, s*(X d).card ≤ n) (mp : 0 < m) (mn : m ≤ n)
    (sp : 0 < s) (cost : 65536*B*s^4 ≤ m) (few : Local T (key m) c s) :
    s*T.card ≤ 17*K*n^2 := by
  have hn : ∀ d ∈ T.image c, (X d).card ≤ n/s := fun d hd =>
    (Nat.le_div_iff_mul_le sp).mpr (by rw [mul_comm];exact r d hd)
  refine (run y h hn mp mn cost few).trans ?_
  calc
    _ = K*n^2 + 16*K*(n/s*s)*n := by ring
    _ ≤ K*n^2 + 16*K*n*n := by gcongr;exact Nat.div_mul_le_self _ _
    _ = _ := by ring
end OrchardRoots.Cascade.Rank
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardRoots.Cascade.Rank
open OrchardRoots.Cascade
variable {P I D J : Type} {A : Finset P} {T U W : Finset I}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {d : D}
    {m n s K H B : ℕ}
variable {key : ℕ → I → J} {pool : ℕ → J → Finset P}
    {t : ℕ} {ok : D → Prop} {hit : D → I → Prop}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rich (ok : D → Prop) (hit : D → I → Prop) (t : ℕ) (U : Finset I) : Prop :=
  ∃ d, ok d ∧ U.card ≤ t*(U.filter (hit d)).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bad (T : Finset I) (g : I → J) (ok : D → Prop) (hit : D → I → Prop) (t : ℕ) :=
  T.filter fun i => rich ok hit t (part T g (g i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Palette (p : I → P × P) (T : Finset I) (ok : D → Prop) (hit : D → I → Prop)
    (X : D → Finset P) (B : ℕ) : Prop where
  inj : Set.InjOn p ↑T
  lies : ∀ d, ok d → ∀ i ∈ T, hit d i → p i ∈ X d ×ˢ X d
  separate : ∀ d, ok d → ∀ e, ok e → d ≠ e → (X d ∩ X e).card ≤ B
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma one_per [Nonempty D] (T : Finset I) (g : I → J) (ok : D → Prop)
    (hit : D → I → Prop) (t : ℕ) :
    ∃ c : I → D, ∃ W ⊆ T, (bad T g ok hit t).card ≤ t*W.card ∧
      (∀ i ∈ W, ok (c i) ∧ hit (c i) i) ∧ ∀ j, ((part W g j).image c).card ≤ 1 := by
  have sel (j : J) : ∃ d : D, rich ok hit t (part T g j) →
      ok d ∧ (part T g j).card ≤ t*((part T g j).filter (hit d)).card := by
    by_cases h : rich ok hit t (part T g j)
    · obtain ⟨d,h⟩ := h
      exact ⟨d,fun _ => h⟩
    exact ⟨Classical.arbitrary _,fun e => False.elim (h e)⟩
  choose f hf using sel
  let c := f ∘ g
  let W := T.filter fun i => ok (c i) ∧ hit (c i) i
  have w : W ⊆ T := filter_subset ..
  refine ⟨c,W,w,?_,fun i hi => (mem_filter.mp hi).2,?_⟩
  · have u : bad T g ok hit t ⊆ T := filter_subset ..
    rw [all_parts (image_mono g u),all_parts (image_mono g w),mul_sum]
    apply sum_le_sum
    intro j _
    by_cases h : rich ok hit t (part T g j)
    · obtain ⟨h₁,h₂⟩ := hf j h
      apply (card_le_card (part_mono u g j)).trans
      apply h₂.trans
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro i hi
      obtain ⟨hp,hu⟩ := mem_filter.mp hi
      obtain ⟨ht,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,by simp only [c,Function.comp_apply,he,h₁,
        hu,and_self]⟩,he⟩
    have nil : part (bad T g ok hit t) g j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ht,he⟩ := mem_filter.mp hi
      exact h (he ▸ (mem_filter.mp ht).2)
    rw [nil,card_empty]
    exact Nat.zero_le _
  intro j
  refine card_le_one.mpr ?_
  intro d hd e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  obtain ⟨k,hk,rfl⟩ := mem_image.mp he
  exact congrArg f ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bad_bound [Nonempty D] (y : Tree T p key pool n K)
    (a : Palette p T ok hit X B) (r : ∀ d, ok d → t^2*(X d).card ≤ n) (mp : 0 < m)
    (mn : m ≤ n) (tp : 0 < t) (cost : 65536*B*(t^2)^4 ≤ m) :
    t*(bad T (key m) ok hit t).card ≤ 17*K*n^2 := by
  obtain ⟨c,W,w,hv,good,one⟩ := one_per T (key m) ok hit t
  have cert {d} (hd : d ∈ W.image c) : ok d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact (good i hi).1
  have hs : Colored p c X W B :=
    ⟨a.inj.mono (show (↑W : Set I) ⊆ ↑T from w),
      fun i hi => a.lies _ (good _ hi).1 i (w hi) (good _ hi).2,
      fun d hd e he => a.separate d (cert hd) e (cert he)⟩
  have h := dispersed (y.sub w) hs (s := t^2) (fun d hd => r d (cert hd)) mp mn
    (by positivity) cost (fun j => (one j).trans (one_le_pow₀ (one_le_pow₀ tp)))
  exact (Nat.mul_le_mul_left _ hv).trans (by rwa [←mul_assoc,←sq])
end OrchardRoots.Cascade.Rank
end
end
section
open Finset
open scoped Classical
noncomputable section
namespace OrchardRoots.Cascade.Rank
open OrchardRoots.Cascade
variable {P I D J : Type} {A : Finset P} {T U W : Finset I}
    {p : I → P × P} {c : I → D} {X : D → Finset P} {g : I → J} {d : D}
    {m n s K H B : ℕ}
variable {key : ℕ → I → J} {pool : ℕ → J → Finset P}
    {t : ℕ} {ok : D → Prop} {hit : D → I → Prop}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def width (B t : ℕ) := 65536*B*(t^2)^4
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Thin (U : Finset I) (key : ℕ → I → J) (ok : D → Prop) (hit : D → I → Prop)
    (B t : ℕ) : Prop :=
  ∀ j d, ok d → t*((part U (key (width B t)) j).filter (hit d)).card ≤ (width B t)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Thin.sub (h : Thin T key ok hit B t) (u : U ⊆ T) : Thin U key ok hit B t := by
  intro j d hd
  exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (part_mono u _ _)))).trans
    (h j d hd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma survivors (y : Tree T p key pool n K) (wp : 0 < width B t) (wn : width B t ≤ n)
    (u : U ⊆ T) (clean : ∀ i ∈ U, i ∉ bad T (key (width B t)) ok hit t) :
    Thin U key ok hit B t := by
  intro j d hd
  let g := key (width B t)
  by_cases ne : (part U g j).Nonempty
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    have small : t*((part T g j).filter (hit d)).card < (part T g j).card := by
      by_contra! h
      apply clean i hi
      apply mem_filter.mpr
      refine ⟨u hi,?_⟩
      change rich ok hit t (part T g (g i))
      rw [eq]
      exact ⟨d,hd,h⟩
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (part_mono u g j)))).trans
      (small.le.trans (y.area _ wp wn j))
  rw [not_nonempty_iff_eq_empty] at ne
  change t*((part U g j).filter (hit d)).card ≤ _
  simp [ne]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem several [Nonempty D] (y : Tree T p key pool n K) (h : Palette p T ok hit X B)
    (bp : 0 < B) (t l : ℕ) (tp : 0 < t) (wn : width B (2^l*t) ≤ n)
    (r : ∀ d, ok d → (2^l*t)^2*(X d).card ≤ n) :
    ∃ U ⊆ T, t*T.card ≤ t*U.card+34*K*n^2 ∧
      ∀ i ≤ l, Thin U key ok hit B (2^i*t) := by
  induction l generalizing t with
  | zero =>
    simp only [pow_zero,one_mul] at wn r
    have wp : 0 < width B t := by unfold width;positivity
    let V := bad T (key (width B t)) ok hit t
    have vc : V ⊆ T := filter_subset ..
    have hb : t*V.card ≤ 17*K*n^2 := bad_bound y h r wp wn tp le_rfl
    refine ⟨T \ V,sdiff_subset,?_,?_⟩
    · have eq := congrArg (t * ·) (card_sdiff_add_card_eq_card vc)
      rw [mul_add] at eq
      rw [show 34*K*n^2 = 2*(17*K*n^2) by ring]
      omega
    intro i hi
    have : i = 0 := by omega
    rw [this,pow_zero,one_mul]
    exact survivors y wp wn sdiff_subset fun _ h => (mem_sdiff.mp h).2
  | succ l ih =>
    have le : t ≤ 2^(l+1)*t := Nat.le_mul_of_pos_left _ (by positivity)
    have wn' : width B t ≤ n := by
      apply le_trans _ wn
      unfold width
      gcongr
    have wp : 0 < width B t := by unfold width;positivity
    have r' (d) (hd : ok d) : t^2*(X d).card ≤ n :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 2)).trans (r d hd)
    let V := bad T (key (width B t)) ok hit t
    have hb : t*V.card ≤ 17*K*n^2 := bad_bound y h r' wp wn' tp le_rfl
    rw [show 2^(l+1)*t = 2^l*(2*t) by rw [pow_succ,mul_assoc]] at wn r
    obtain ⟨W,wt,loss,hh⟩ := ih (2*t) (by positivity) wn r
    refine ⟨W \ V,sdiff_subset.trans wt,?_,?_⟩
    · have eq := Nat.mul_le_mul_left t (card_le_card_sdiff_add_card (s := W) (t := V))
      rw [mul_add] at eq
      rw [mul_assoc 2 t,mul_assoc 2 t] at loss
      rw [show 34*K*n^2 = 2*(17*K*n^2) by ring] at loss ⊢
      omega
    rintro (_|i) hi
    · rw [pow_zero,one_mul]
      exact survivors y wp wn' (sdiff_subset.trans wt) fun _ h => (mem_sdiff.mp h).2
    rw [pow_succ,mul_assoc]
    exact (hh i (by omega)).sub sdiff_subset
end OrchardRoots.Cascade.Rank
end
end
section
section SourceFamily
open EuclideanGeometry
namespace OrchardTriple
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Family where
  points : Finset (EuclideanSpace ℝ (Fin 2))
  centers : Finset (EuclideanSpace ℝ (Fin 2))
  mark : (EuclideanSpace ℝ (Fin 2)) → Fin 3 → (EuclideanSpace ℝ (Fin 2))
end OrchardTriple
end SourceFamily
section SourceFiniteAverage
open Finset EuclideanGeometry
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Average
variable {α : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shift (π : Equiv.Perm α) (m : ℕ) (f : α → ℝ) (x : α) : ℝ :=
  𝔼 k ∈ range m, f ((π ^ k) x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_def (π : Equiv.Perm α) (m : ℕ) (f : α → ℝ) (x : α) :
    shift π m f x = (∑ k ∈ range m, f ((π ^ k) x)) / m := by
  rw [shift, expect_eq_sum_div_card, card_range]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem shift_zero (π : Equiv.Perm α) (f : α → ℝ) (x : α) : shift π 0 f x = 0 := by
  simp [shift_def]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_abs_le (π : Equiv.Perm α) (m : ℕ) (f : α → ℝ) (x : α) :
    |shift π m f x| ≤ shift π m (fun y => |f y|) x := abs_expect_le _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_add (π : Equiv.Perm α) (m : ℕ) (f g : α → ℝ) (x : α) :
    shift π m (fun y => f y + g y) x = shift π m f x + shift π m g x :=
  expect_add_distrib _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_sub (π : Equiv.Perm α) (m : ℕ) (f g : α → ℝ) (x : α) :
    shift π m (fun y => f y - g y) x = shift π m f x - shift π m g x :=
  expect_sub_distrib _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_const (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (c : ℝ) (x : α) :
    shift π m (fun _ => c) x = c := expect_const (nonempty_range_iff.mpr hm.ne') _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_le (π : Equiv.Perm α) (m : ℕ) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) (x : α) :
    shift π m f x ≤ shift π m g x := expect_le_expect fun _ _ => h _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_nonneg (π : Equiv.Perm α) (m : ℕ) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) (x : α) :
    0 ≤ shift π m f x := expect_nonneg fun _ _ => h _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_upper (π : Equiv.Perm α) (m : ℕ) {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, f x ≤ M) (x : α) : shift π m f x ≤ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hM
  · exact expect_le (nonempty_range_iff.mpr hm.ne') (fun k _ => h _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_bound (π : Equiv.Perm α) (m : ℕ) {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, |f x| ≤ M) (x : α) : |shift π m f x| ≤ M :=
  (shift_abs_le _ _ _ _).trans (shift_upper π m hM h x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem perm_mean [Fintype α] (π : Equiv.Perm α) (f : α → ℝ) :
    𝔼 x, f (π x) = 𝔼 x, f x := Fintype.expect_equiv π _ _ (fun _ => rfl)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_mean [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (f : α → ℝ) :
    𝔼 x, shift π m f x = 𝔼 x, f x := by
  unfold shift
  rw [expect_comm]
  simp only [perm_mean]
  exact expect_const (nonempty_range_iff.mpr hm.ne') _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_L1 [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (f : α → ℝ) :
    𝔼 x, |shift π m f x| ≤ 𝔼 x, |f x| :=
  (expect_le_expect (fun _ _ => shift_abs_le _ _ _ _)).trans_eq (shift_mean _ hm _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sq_expect {S : Finset α} (hs : S.Nonempty) (f : α → ℝ) :
    (𝔼 x ∈ S, f x)^2 ≤ 𝔼 x ∈ S, (f x)^2 := by
  let a := 𝔼 x ∈ S, f x
  have ht : 𝔼 x ∈ S, (2*a * f x - a^2) ≤ 𝔼 x ∈ S, (f x)^2 := by
    exact expect_le_expect fun x _ => by nlinarith only [sq_nonneg (f x - a)]
  rw [expect_sub_distrib, ← mul_expect, expect_const hs] at ht
  unfold a at ht
  linarith only [ht]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_L2 [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (f : α → ℝ) :
    𝔼 x, (shift π m f x)^2 ≤ 𝔼 x, (f x)^2 := by
  rw [← shift_mean π hm (fun x => (f x)^2)]
  exact expect_le_expect fun x _ => sq_expect (nonempty_range_iff.mpr hm.ne') _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def peak (π : Equiv.Perm α) (K : ℕ) (f : α → ℝ) (x : α) : ℝ :=
  (range (K + 1)).sup' (nonempty_range_iff.mpr (by omega))
    (fun m => ∑ j ∈ range m, f ((π ^ j) x))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem le_peak (π : Equiv.Perm α) {m K : ℕ} (hm : m ≤ K) (f : α → ℝ) (x : α) :
    ∑ j ∈ range m, f ((π ^ j) x) ≤ peak π K f x :=
  le_sup' (s := range (K+1)) (fun l => ∑ j ∈ range l, f ((π ^ j) x)) (mem_range.mpr (by omega))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem peak_nonneg (π : Equiv.Perm α) (K : ℕ) (f : α → ℝ) (x : α) :
    0 ≤ peak π K f x := by simpa using le_peak π (Nat.zero_le K) f x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem peak_step {π : Equiv.Perm α} {K : ℕ} {f : α → ℝ} {x : α}
    (h : 0 < peak π K f x) : peak π K f x ≤ f x + peak π K f (π x) := by
  unfold peak at h ⊢
  obtain ⟨m, hm, he⟩ := exists_mem_eq_sup' (s := range (K+1))
    (nonempty_range_iff.mpr (by omega)) (fun m => ∑ j ∈ range m, f ((π ^ j) x))
  rw [he] at h ⊢
  rcases m with _ | m
  · simp at h
  · rw [sum_range_succ']
    simp only [pow_succ, Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply, add_comm _ (f x)]
    have hk := mem_range.mp hm
    exact add_le_add_right (le_peak π (by omega : m ≤ K) f (π x)) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def maximal (π : Equiv.Perm α) (K : ℕ) (f : α → ℝ) (x : α) : ℝ :=
  (range (K+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun m => shift π m f x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem le_maximal (π : Equiv.Perm α) {m K : ℕ} (hm : m ≤ K) (f : α → ℝ) (x : α) :
    shift π m f x ≤ maximal π K f x :=
  le_sup' (s := range (K+1)) (fun l => shift π l f x) (mem_range.mpr (by omega))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem maximal_nonneg (π : Equiv.Perm α) (K : ℕ) (f : α → ℝ) (x : α) :
    0 ≤ maximal π K f x := by simpa using le_maximal π (Nat.zero_le K) f x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem maximal_upper (π : Equiv.Perm α) (K : ℕ) {f : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, f x ≤ M) (x : α) : maximal π K f x ≤ M :=
  sup'_le _ _ (fun m _ => shift_upper π m hM hf x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem peak_positive {π : Equiv.Perm α} {K : ℕ} {f : α → ℝ} {x : α} {t : ℝ} (ht : 0 < t)
    (h : t < maximal π K f x) : 0 < peak π K (fun y => f y - t) x := by
  obtain ⟨m, hm, he⟩ := exists_mem_eq_sup' (s := range (K+1))
    (nonempty_range_iff.mpr (by omega)) (fun m => shift π m f x)
  change t < (range (K+1)).sup' _ _ at h
  rw [he] at h
  have hpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp only [shift_zero] at h; linarith)
  apply lt_of_lt_of_le _ (le_peak π (Nat.le_of_lt_succ (mem_range.mp hm)) _ x)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [shift_def, lt_div_iff₀ (by positivity : 0 < (m : ℝ))] at h
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem maximal_weak [Fintype α] (π : Equiv.Perm α) (K : ℕ) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    (𝔼 x, if t < maximal π K f x then t else 0) ≤ 𝔼 x, f x := by
  let F := peak π K (fun y => f y - t)
  have h (x : α) : (if t < maximal π K f x then t else 0) ≤ f x + F (π x) - F x := by
    by_cases h : 0 < F x
    · have hstep : F x ≤ f x - t + F (π x) := peak_step h
      split <;> linarith
    · rw [if_neg (mt (peak_positive ht) h)]
      exact sub_nonneg.mpr ((le_of_not_gt h).trans (add_nonneg (hf x) (peak_nonneg _ _ _ _)))
  have ht' := expect_le_expect (s := (univ : Finset α)) fun x _ => h x
  rwa [expect_sub_distrib, expect_add_distrib, perm_mean, add_sub_cancel_right] at ht'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem maximal_L1 [Fintype α] [Nonempty α] (π : Equiv.Perm α) (K : ℕ) {f : α → ℝ}
    {M t : ℝ} (hM : 0 ≤ M) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ M) (ht : 0 < t) :
    𝔼 x, maximal π K f x ≤ t + M / t * 𝔼 x, f x := by
  have h (x : α) : maximal π K f x ≤ t + M / t * (if t < maximal π K f x then t else 0) := by
    split
    · rw [div_mul_cancel₀ _ ht.ne']
      exact (maximal_upper π K hM hb x).trans (le_add_of_nonneg_left ht.le)
    · rw [mul_zero, add_zero]
      exact le_of_not_gt ‹¬ _›
  have ht' := expect_le_expect (s := (univ : Finset α)) fun x _ => h x
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at ht'
  exact ht'.trans (by gcongr t + M / t * ?_; exact maximal_weak π K hf ht)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_comm {π σ : Equiv.Perm α} (hc : Commute π σ) (m k : ℕ)
    (f : α → ℝ) : shift π m (shift σ k f) = shift σ k (shift π m f) := by
  funext x
  unfold shift
  rw [expect_comm]
  exact expect_congr rfl fun j _ => expect_congr rfl fun i _ =>
    congrArg f (congrArg (fun τ : Equiv.Perm α => τ x) ((hc.pow_pow i j).eq.symm))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_step (π : Equiv.Perm α) (m : ℕ) {f : α → ℝ} {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (x : α) : |shift π m f (π x) - shift π m f x| ≤ 2*M/m := by
  have he : (∑ j ∈ range m, f ((π ^ j) (π x))) - (∑ j ∈ range m, f ((π ^ j) x)) =
      f ((π ^ m) x) - f x := by
    have e := (sum_range_succ' (fun j => f ((π ^ j) x)) m).symm.trans
      (sum_range_succ (fun j => f ((π ^ j) x)) m)
    simp only [pow_succ, Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at e
    linarith
  rw [shift_def, shift_def, ← sub_div, he, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by linarith [hb ((π ^ m) x), hb x])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_pow (π : Equiv.Perm α) (m j : ℕ) {f : α → ℝ} {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) (x : α) :
    |shift π m f ((π ^ j) x) - shift π m f x| ≤ 2*M*j/m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    apply (abs_sub_le _ (shift π m f ((π ^ j) x)) _).trans
    apply (add_le_add (shift_step π m hb _) ih).trans
    push_cast
    exact le_of_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_twice (π : Equiv.Perm α) (m : ℕ) {k : ℕ} (hk : 0 < k)
    {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) (x : α) :
    |shift π m (shift π k f) x - shift π m f x| ≤ 2*M*k/m := by
  rw [shift_comm (Commute.refl π)]
  conv_lhs =>
    rhs
    rw [← expect_const (nonempty_range_iff.mpr hk.ne') (shift π m f x)]
  unfold shift
  rw [← expect_sub_distrib]
  apply le_trans (abs_expect_le _ _)
  apply expect_le (nonempty_range_iff.mpr hk.ne')
  intro j hj
  apply (shift_pow π m j hb x).trans
  gcongr
  exact le_of_lt (mem_range.mp hj)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sq_le_sq_add {x y d M : ℝ} (hb : |y| ≤ M) (he : |x - y| ≤ d) :
    y^2 ≤ x^2 + 2*M*d := by
  have h : y*(y-x) ≤ M*d := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_sub_comm y]
    exact mul_le_mul hb he (abs_nonneg _) ((abs_nonneg _).trans hb)
  nlinarith only [h, sq_nonneg (x-y)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_energy [Fintype α] [Nonempty α] (π : Equiv.Perm α)
    {m k n : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    {f : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    (𝔼 x, (shift π m f x - shift π k f x)^2) + 4*(𝔼 x, (shift π n f x)^2) ≤
      2*(𝔼 x, (shift π m f x)^2) + 2*(𝔼 x, (shift π k f x)^2) +
      (8*M^2*(m+k))/n := by
  let a := shift π m f
  let b := shift π k f
  let c := shift π n f
  let u := fun x => a x + b x
  have e (x : α) : 4*(c x)^2 ≤ (shift π n u x)^2 + (8*M^2*(m+k))/n := by
    have hc : |2 * c x| ≤ 2*M := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (shift_bound π n hM hb _) (by norm_num)
    have h : |shift π n u x - 2 * c x| ≤ 2*M*m/n + 2*M*k/n := by
      unfold u
      rw [shift_add, show shift π n a x + shift π n b x - 2*c x =
          (shift π n a x - c x) + (shift π n b x - c x) by ring]
      exact (abs_add_le _ _).trans
        (add_le_add (shift_twice π n hm hM hb x) (shift_twice π n hk hM hb x))
    have he := sq_le_sq_add hc h
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have h := expect_le_expect (s := (univ : Finset α)) fun x _ => e x
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at h
  have huh := shift_L2 π hn u
  have hp : (𝔼 x, (a x-b x)^2) + (𝔼 x, (u x)^2) = 2*(𝔼 x, (a x)^2)+2*(𝔼 x, (b x)^2) := by
    rw [← expect_add_distrib, mul_expect, mul_expect, ← expect_add_distrib]
    apply expect_congr rfl
    intro x _
    unfold u
    ring
  change (𝔼 x, (a x-b x)^2) + 4*(𝔼 x, (c x)^2) ≤ _
  dsimp only [a, b, c, u] at h huh hp ⊢
  linarith only [h, huh, hp]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_inverse_reindex (π : Equiv.Perm α) (m : ℕ) (f : α → ℝ) (x : α) :
    shift π⁻¹ m f x = shift π m f ((π⁻¹ ^ (m-1)) x) := by
  rw [shift_def, shift_def, ← sum_range_reflect (fun j => f ((π⁻¹ ^ j) x)) m]
  apply congrArg (· / (m : ℝ))
  apply sum_congr rfl
  intro i hi
  have h : m-1 = i+(m-1-i) := by have := mem_range.mp hi; omega
  calc f ((π⁻¹ ^ (m-1-i)) x)
    _ = f ((π ^ i) ((π⁻¹ ^ (i + (m-1-i))) x)) := by
      rw [pow_add, Equiv.Perm.mul_apply, inv_pow π i, ← Equiv.Perm.mul_apply, mul_inv_cancel]
      rfl
    _ = _ := by rw [← h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_dual [Fintype α] (π : Equiv.Perm α) (m : ℕ) (f g : α → ℝ) :
    (𝔼 x, shift π m f x * g x) = 𝔼 x, f x * shift π⁻¹ m g x := by
  simp only [shift, expect_mul, mul_expect]
  rw [expect_comm, expect_comm (f := fun x j => f x * g ((π⁻¹ ^ j) x))]
  apply expect_congr rfl
  intro j _
  apply Fintype.expect_equiv (π ^ j)
  intro x
  rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem jump_pow [Fintype α] (π : Equiv.Perm α) (j : ℕ) (g : α → ℝ) :
    (𝔼 x, |g ((π ^ j) x) - g x|) ≤ j * 𝔼 x, |g (π x) - g x| := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply]
    have h := expect_le_expect (s := (univ : Finset α))
      fun x _ => abs_sub_le (g (π ((π ^ j) x))) (g ((π ^ j) x)) (g x)
    rw [expect_add_distrib, perm_mean (π ^ j) (fun x => |g (π x) - g x|)] at h
    rw [Nat.cast_succ]
    linarith only [h, ih]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem jump_inv [Fintype α] (π : Equiv.Perm α) (g : α → ℝ) :
    (𝔼 x, |g (π⁻¹ x) - g x|) = 𝔼 x, |g (π x) - g x| := by
  apply Fintype.expect_equiv π⁻¹
  intro x
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, abs_sub_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_jump [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (g : α → ℝ) :
    (𝔼 x, |shift π m g x - g x|) ≤ m * 𝔼 x, |g (π x) - g x| := by
  have h (x : α) : |shift π m g x - g x| ≤ 𝔼 j ∈ range m, |g ((π ^ j) x) - g x| := by
    calc |shift π m g x - g x|
      _ = |𝔼 j ∈ range m, (g ((π ^ j) x) - g x)| := by
        rw [expect_sub_distrib, expect_const (nonempty_range_iff.mpr hm.ne'), shift]
      _ ≤ _ := abs_expect_le _ _
  apply (expect_le_expect fun x _ => h x).trans
  rw [expect_comm]
  apply expect_le (nonempty_range_iff.mpr hm.ne')
  intro j hj
  apply (jump_pow π j g).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt (mem_range.mp hj))
    (expect_nonneg fun _ _ => abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expect_product_sub [Fintype α] {f : α → ℝ} (g h : α → ℝ) {M : ℝ}
    (hb : ∀ x, |f x| ≤ M) :
    |(𝔼 x, f x * g x) - 𝔼 x, f x * h x| ≤ M * 𝔼 x, |g x - h x| := by
  rw [← expect_sub_distrib, mul_expect]
  apply (abs_expect_le _ _).trans
  apply expect_le_expect
  intro x _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shift_tester [Fintype α] (π : Equiv.Perm α) {m : ℕ} (hm : 0 < m)
    {f : α → ℝ} (g : α → ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    |(𝔼 x, shift π m f x * g x) - 𝔼 x, f x * g x| ≤ M * (m * 𝔼 x, |g (π x) - g x|) := by
  rw [shift_dual, ← jump_inv π g]
  exact (expect_product_sub _ _ hb).trans (mul_le_mul_of_nonneg_left (shift_jump π⁻¹ hm g) hM)
end Average
end OrchardTriple.FiniteRank
end
end SourceFiniteAverage
section SourceFiniteArrays
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem U_le : U ≤ atTop := Ultrafilter.of_le _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def limit {X : Type*} [TopologicalSpace X] [Nonempty X] (f : ℕ → X) : X := U.limUnder f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem limit_compact {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {f : ℕ → X} {s : Set X} (hs : IsCompact s) (h : ∀ᶠ n in U, f n ∈ s) :
    Tendsto f U (𝓝 (limit f)) := by
  obtain ⟨x, _, hx⟩ := hs.ultrafilter_le_nhds' ((Ultrafilter.of atTop).map f) h
  rw [Ultrafilter.coe_map] at hx
  have ht : Tendsto f U (𝓝 x) := hx
  rwa [limit, ht.limUnder_eq]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem limit_bounded {f : ℕ → ℝ} {M : ℝ} (h : ∀ᶠ n in U, |f n| ≤ M) :
    Tendsto f U (𝓝 (limit f)) :=
  limit_compact (isCompact_Icc (a := -M) (b := M)) (h.mono fun _ hn => abs_le.mp hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem limit_nonneg {f : ℕ → ℝ} {M : ℝ} (h : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ M) :
    Tendsto f U (𝓝 (limit f)) :=
  limit_compact (isCompact_Icc (a := 0) (b := M)) (.of_forall fun n => ⟨h n, hb n⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slow (p : ℕ → ℕ → Prop) (h : ∀ j, ∀ᶠ n in U, p j n) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ ∀ᶠ n in U, ∀ j ≤ ν n, p j n := by
  let q := fun n k => ∀ j ≤ k, p j n
  let ν := fun n => Nat.findGreatest (q n) n
  have hq (k : ℕ) : ∀ᶠ n in U, q n k := by
    exact (eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => h j
  refine ⟨ν, tendsto_atTop.mpr ?_, ?_⟩
  · intro k
    filter_upwards [hq k, (eventually_ge_atTop k).filter_mono U_le] with n hn hkn
    exact Nat.le_findGreatest hkn hn
  · filter_upwards [hq 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Values (Ω : ℕ → Type*) := ∀ n, Ω n → ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Perms (Ω : ℕ → Type*) := ∀ n, Equiv.Perm (Ω n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Bounded (f : Values Ω) (M : ℝ) : Prop := ∀ n x, |f n x| ≤ M
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def mean (f : Values Ω) (n : ℕ) : ℝ := 𝔼 x, f n x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def mass (f : Values Ω) (n : ℕ) : ℝ := 𝔼 x, |f n x|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def diff (f g : Values Ω) (n : ℕ) : ℝ := 𝔼 x, |f n x - g n x|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Near (f g : Values Ω) : Prop := Tendsto (diff f g) U (𝓝 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Approaches (F : ℕ → Values Ω) (g : Values Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in U, diff (F j) g n ≤ ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Coherent (F : ℕ → Values Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ j ≥ K, ∀ k ≥ K, ∀ᶠ n in U, diff (F j) (F k) n ≤ ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem toward_zero {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, f n ≤ ε) : Tendsto f U (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => .of_forall fun n => ha.trans_le (h n), ?_⟩
  intro ε hε
  exact (ht (ε/2) (by linarith)).mono fun _ hn => hn.trans_lt (by linarith)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mass_nonneg (f : Values Ω) (n : ℕ) : 0 ≤ mass f n :=
  expect_nonneg fun _ _ => abs_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem diff_nonneg (f g : Values Ω) (n : ℕ) : 0 ≤ diff f g n :=
  expect_nonneg fun _ _ => abs_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem diff_comm (f g : Values Ω) (n : ℕ) : diff f g n = diff g f n := by
  exact expect_congr rfl fun _ _ => abs_sub_comm _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem diff_triangle (f g h : Values Ω) (n : ℕ) :
    diff f h n ≤ diff f g n + diff g h n := by
  unfold diff
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => abs_sub_le _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem diff_le (f g : Values Ω) (n : ℕ) : diff f g n ≤ mass f n + mass g n := by
  unfold diff mass
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => abs_sub _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem diff_means (f g : Values Ω) (n : ℕ) :
    |mean f n - mean g n| ≤ diff f g n := by
  unfold mean
  rw [← expect_sub_distrib]
  exact abs_expect_le _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem diff_masses (f g : Values Ω) (n : ℕ) :
    |mass f n - mass g n| ≤ diff f g n := by
  unfold mass
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le_expect fun _ _ => abs_abs_sub_abs_le_abs_sub _ _)
section
variable [∀ n, Nonempty (Ω n)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.mass_le {f : Values Ω} {M : ℝ} (hf : Bounded f M) (n : ℕ) :
    mass f n ≤ M := expect_le univ_nonempty fun x _ => hf n x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.limit_mean {f : Values Ω} {M : ℝ} (hf : Bounded f M) :
    Tendsto (mean f) U (𝓝 (limit (mean f))) :=
  limit_bounded (.of_forall fun n => (abs_expect_le _ _).trans (hf.mass_le n))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.limit_mass {f : Values Ω} {M : ℝ} (hf : Bounded f M) :
    Tendsto (mass f) U (𝓝 (limit (mass f))) :=
  limit_nonneg (mass_nonneg _) hf.mass_le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.limit_diff {f g : Values Ω} {M K : ℝ} (hf : Bounded f M) (hg : Bounded g K) :
    Tendsto (diff f g) U (𝓝 (limit (diff f g))) :=
  limit_nonneg (diff_nonneg _ _) fun n => (diff_le f g n).trans (add_le_add (hf.mass_le n) (hg.mass_le n))
end
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Near.refl (f : Values Ω) : Near f f := by
  have e : diff f f = fun _ => 0 := by funext n; simp [diff]
  rw [Near, e]
  exact tendsto_const_nhds
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Near.symm {f g : Values Ω} (h : Near f g) : Near g f := by
  rwa [Near, show diff g f = diff f g by funext n; exact diff_comm _ _ _]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Near.trans {f g h : Values Ω} (hfg : Near f g) (hgh : Near g h) : Near f h := by
  have hh := Filter.Tendsto.add hfg hgh
  rw [add_zero] at hh
  exact squeeze_zero (diff_nonneg f h) (diff_triangle f g h) hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Near.eventually {f g : Values Ω} (h : Near f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, diff f g n ≤ ε := (tendsto_order.mp h).2 ε hε |>.mono fun _ hn => hn.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Near.of_eventually {f g : Values Ω}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, diff f g n ≤ ε) : Near f g :=
  toward_zero (diff_nonneg _ _) h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Approaches.unique {F : ℕ → Values Ω} {g h : Values Ω}
    (hg : Approaches F g) (hh : Approaches F h) : Near g h := by
  apply Near.of_eventually
  intro ε hε
  have he : 0 < ε/2 := by linarith
  obtain ⟨j, hj, hj'⟩ := ((hg _ he).and (hh _ he)).exists
  filter_upwards [hj, hj'] with n hn hn'
  rw [diff_comm] at hn
  linarith only [diff_triangle g (F j) h n, hn, hn']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Coherent.exists {F : ℕ → Values Ω} (h : Coherent F) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ Approaches F (fun n => F (ν n) n) := by
  choose K hK using fun i : ℕ => h (1/(i+1)) (by positivity)
  let p := fun l n => ∀ i ≤ l, ∀ j ≤ l, ∀ k ≤ l, K i ≤ j → K i ≤ k →
    diff (F j) (F k) n ≤ 1/(i+1)
  have hp (l : ℕ) : ∀ᶠ n in U, p l n := by
    refine (eventually_all_finite (Set.finite_Iic l)).mpr fun i _ =>
      (eventually_all_finite (Set.finite_Iic l)).mpr fun j _ =>
      (eventually_all_finite (Set.finite_Iic l)).mpr fun k _ => ?_
    by_cases hj : K i ≤ j
    · by_cases hk : K i ≤ k
      · exact (hK i j hj k hk).mono fun _ hn _ _ => hn
      · exact .of_forall fun _ _ hn => (hk hn).elim
    · exact .of_forall fun _ hn => (hj hn).elim
  obtain ⟨ν, hν, hv⟩ := slow p hp
  refine ⟨ν, hν, ?_⟩
  intro ε hε
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (K i)] with j hj
  filter_upwards [hv, hν.eventually (eventually_ge_atTop i), hν.eventually (eventually_ge_atTop j)]
    with n hn hin hjn
  exact (hn (ν n) le_rfl i hin j hjn (ν n) le_rfl hj (hj.trans hjn)).trans hi.le
end Arrays
end OrchardTriple.FiniteRank
end
end SourceFiniteArrays
section SourceFiniteProjection
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Arrays
open Average
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def act (π : Perms Ω) (f : Values Ω) : Values Ω := fun n x => f n (π n x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def inv (π : Perms Ω) : Perms Ω := fun n => (π n)⁻¹
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def power (π : Perms Ω) (k : ℕ) : Perms Ω := fun n => π n ^ k
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shifts (π : Perms Ω) (f : Values Ω) (m : ℕ) : Values Ω := fun n => shift (π n) m (f n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Invariant (π : Perms Ω) (f : Values Ω) : Prop := Near (act π f) f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Projects (π : Perms Ω) (f g : Values Ω) : Prop := Approaches (shifts π f) g
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def energy (π : Perms Ω) (f : Values Ω) (m n : ℕ) : ℝ :=
  𝔼 x, (shifts π f m n x)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def asymptotic (π : Perms Ω) (f : Values Ω) (m : ℕ) : ℝ := limit (energy π f m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] in
theorem Bounded.average {f : Values Ω} {M : ℝ} (hf : Bounded f M) (hM : 0 ≤ M)
    (π : Perms Ω) (m : ℕ) : Bounded (shifts π f m) M :=
  fun n => shift_bound (π n) m hM (hf n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energy_nonneg (π : Perms Ω) (f : Values Ω) (m n : ℕ) :
    0 ≤ energy π f m n := expect_nonneg fun _ _ => sq_nonneg _
section
variable [∀ n, Nonempty (Ω n)] {π : Perms Ω} {f : Values Ω} {M : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] in
theorem Bounded.nonneg (hf : Bounded f M) : 0 ≤ M :=
  (abs_nonneg _).trans (hf 0 (Classical.arbitrary (Ω 0)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.limit_energy (hf : Bounded f M) (π : Perms Ω) (m : ℕ) :
    Tendsto (energy π f m) U (𝓝 (asymptotic π f m)) := by
  apply limit_nonneg (M := M^2) (energy_nonneg _ _ _)
  intro n
  exact expect_le univ_nonempty fun x _ => sq_le_sq' (abs_le.mp (hf.average hf.nonneg π m n x)).1
    (abs_le.mp (hf.average hf.nonneg π m n x)).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.asymptotic_le (hf : Bounded f M) (π : Perms Ω) {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) :
    asymptotic π f k ≤ asymptotic π f m + 4*M^2*m/k := by
  apply le_of_tendsto_of_tendsto' (hf.limit_energy π k)
    ((hf.limit_energy π m).add_const _)
  intro n
  have h := shift_energy (π n) hm hm hk hf.nonneg (hf n)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Fintype.expect_const, zero_add] at h
  simp only [energy, Arrays.shifts, div_eq_mul_inv] at h ⊢
  linarith only [h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.energy_converges (hf : Bounded f M) (π : Perms Ω) :
    ∃ β : ℝ, (∀ m : ℕ, 0 < m → β ≤ asymptotic π f m) ∧
      Tendsto (asymptotic π f) atTop (𝓝 β) := by
  let S := (asymptotic π f) '' Set.Ioi 0
  have hS : S.Nonempty := ⟨_, 1, by simp, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, _, rfl⟩
    exact ge_of_tendsto (hf.limit_energy π m) (.of_forall (energy_nonneg π f m))
  have hl (m : ℕ) (hm : 0 < m) : sInf S ≤ asymptotic π f m := csInf_le hb ⟨m, hm, rfl⟩
  refine ⟨sInf S, hl, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact ha.trans_le (hl m hm)
  · intro a ha
    obtain ⟨_, ⟨m, hm, rfl⟩, hma⟩ := exists_lt_of_csInf_lt hS ha
    have ht : Tendsto (fun k : ℕ => 4*M^2*m/k) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop _
    filter_upwards [(tendsto_order.mp ht).2 _ (sub_pos.mpr hma), eventually_gt_atTop 0]
      with k hk hk'
    apply (hf.asymptotic_le π hm hk').trans_lt
    linarith only [hk]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.coherent (hf : Bounded f M) (π : Perms Ω) : Coherent (shifts π f) := by
  obtain ⟨β, hl, he⟩ := hf.energy_converges π
  intro ε hε
  have he' : β < β + ε^2/8 := lt_add_of_pos_right _ (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (((tendsto_order.mp he).2 _ he').and (eventually_gt_atTop 0))
  refine ⟨K, ?_⟩
  intro j hj k hk
  obtain ⟨hj', hj0⟩ := hK j hj
  obtain ⟨hk', hk0⟩ := hK k hk
  have ht : Tendsto (fun r : ℕ => 8*M^2*(j+k)/r) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨r, hr, hr0⟩ := (((tendsto_order.mp ht).2 (ε^2/4) (by positivity)).and
    (eventually_gt_atTop 0)).exists
  have hr' : β - ε^2/16 < asymptotic π f r := by
    exact (sub_lt_self _ (by positivity : 0 < ε^2/16)).trans_le (hl _ hr0)
  filter_upwards [(tendsto_order.mp (hf.limit_energy π j)).2 _ hj',
    (tendsto_order.mp (hf.limit_energy π k)).2 _ hk',
    (tendsto_order.mp (hf.limit_energy π r)).1 _ hr'] with n h1 h2 h3
  have h4 := shift_energy (π n) hj0 hk0 hr0 hf.nonneg (hf n)
  have h5 := sq_expect univ_nonempty
    (fun x => |shift (π n) j (f n) x - shift (π n) k (f n) x|)
  simp only [sq_abs] at h5
  apply le_of_sq_le_sq _ hε.le
  simp only [energy, diff, Arrays.shifts] at h1 h2 h3 ⊢
  linarith only [h1, h2, h3, h4, h5, hr]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.project (hf : Bounded f M) (π : Perms Ω) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ Projects π f (fun n => shifts π f (ν n) n) :=
  (hf.coherent π).exists
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Bounded.projects (hf : Bounded f M) (π : Perms Ω) :
    ∃ g : Values Ω, Bounded g M ∧ Projects π f g := by
  obtain ⟨ν, _, hp⟩ := hf.project π
  exact ⟨_, fun n => hf.average hf.nonneg π (ν n) n, hp⟩
end
variable {f g h : Values Ω} {π σ : Perms Ω}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem diff_act (π : Perms Ω) (f g : Values Ω) (n : ℕ) :
    diff (act π f) (act π g) n = diff f g n :=
  perm_mean (π n) (fun x => |f n x - g n x|)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Near.map (h : Near f g) (π : Perms Ω) : Near (act π f) (act π g) := by
  rwa [Near, show diff (act π f) (act π g) = diff f g by funext n; exact diff_act _ _ _ _]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.congr (hi : Invariant π f) (h : Near f g) : Invariant π g :=
  ((h.symm.map π).trans hi).trans h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Near.scale_zero {r : ℝ} (h : Near f g) :
    Tendsto (fun n => r * diff f g n) U (𝓝 0) := by
  simpa only [mul_zero] using Filter.Tendsto.const_mul r h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.inverse (h : Invariant π f) : Invariant (inv π) f := by
  have he : diff (act (inv π) f) f = diff (act π f) f := by
    funext n
    exact jump_inv (π n) (f n)
  rwa [Invariant, Near, he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.iterate (h : Invariant π f) (j : ℕ) : Invariant (power π j) f :=
  squeeze_zero (diff_nonneg _ _) (fun n => jump_pow (π n) j (f n)) (Near.scale_zero h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Invariant.average (h : Invariant π f) {m : ℕ} (hm : 0 < m) :
    Near (shifts π f m) f :=
  squeeze_zero (diff_nonneg _ _) (fun n => shift_jump (π n) hm (f n)) (Near.scale_zero h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Approaches.invariant {F : ℕ → Values Ω} (h : Approaches F g)
    (hi : ∀ j, Invariant π (F j)) : Invariant π g := by
  apply Near.of_eventually
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨j, hj⟩ := (h _ he).exists
  filter_upwards [hj, Near.eventually (hi j) he] with n hn hn'
  have ha := diff_triangle (act π g) (act π (F j)) g n
  rw [diff_act, diff_comm g] at ha
  linarith only [ha, hn, hn', diff_triangle (act π (F j)) (F j) g n]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Approaches.congr {F : ℕ → Values Ω} (h : Approaches F g) (h' : Near g f) :
    Approaches F f := by
  intro ε hε
  have he : 0 < ε/2 := by linarith
  filter_upwards [h _ he] with j hj
  filter_upwards [hj, h'.eventually he] with n hn hn'
  linarith only [hn, hn', diff_triangle (F j) g f n]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem diff_shifts (π : Perms Ω) (f g : Values Ω) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    diff (shifts π f m) (shifts π g m) n ≤ diff f g n := by
  simpa only [diff, shifts, shift_sub] using shift_L1 (π n) hm (fun x => f n x - g n x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.left (hp : Projects π f g) (h' : Near f h) : Projects π h g := by
  intro ε hε
  have he : 0 < ε/2 := by linarith
  filter_upwards [hp _ he, eventually_gt_atTop 0] with j hj hj0
  filter_upwards [hj, h'.symm.eventually he] with n hn hn'
  linarith only [hn, hn', diff_shifts π h f hj0 n,
    diff_triangle (shifts π h j) (shifts π f j) g n]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.inverse (hp : Projects π f g) (hi : Invariant π g) : Projects (inv π) f g := by
  intro ε hε
  have he : 0 < ε/2 := by linarith
  filter_upwards [hp _ he] with j hj
  let ρ := power (inv π) (j-1)
  have heq : shifts (inv π) f j = act ρ (shifts π f j) := by
    funext n x
    exact shift_inverse_reindex (π n) j (f n) x
  filter_upwards [hj, Near.eventually (hi.inverse.iterate (j-1)) he] with n hn hn'
  rw [heq]
  apply (diff_triangle _ (act ρ g) _ _).trans
  rw [diff_act]
  exact (add_le_add hn hn').trans (by linarith)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem small_mul {ε : ℝ} (hε : 0 < ε) (M : ℝ) : ∃ t : ℝ, 0 < t ∧ M*t < ε := by
  refine ⟨ε/(|M|+1), by positivity, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right (le_abs_self M) hε.le
  linarith
section
variable [∀ n, Nonempty (Ω n)] {M : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.invariant (hp : Projects π f g) (hf : Bounded f M) : Invariant π g := by
  obtain ⟨ν, hν, hv⟩ := hf.project π
  let a := fun n => shifts π f (ν n) n
  have ha : Invariant π a := by
    have ht : Tendsto (fun n => 2*M/(ν n)) U (𝓝 (0 : ℝ)) :=
      (tendsto_natCast_atTop_atTop.comp hν).const_div_atTop _
    apply squeeze_zero (diff_nonneg _ _) _ ht
    intro n
    exact expect_le univ_nonempty fun x _ => shift_step (π n) (ν n) (hf n) x
  exact ha.congr (Approaches.unique hv hp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.tester {z : Values Ω} {K : ℝ} (hp : Projects π f g)
    (hf : Bounded f M) (hz : Bounded z K) (hi : Invariant π z) :
    Tendsto (fun n => (𝔼 x, z n x * g n x) - 𝔼 x, z n x * f n x) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t, ht, hK⟩ := small_mul (half_pos hε) K
  obtain ⟨m, hm, hm'⟩ := ((hp t ht).and (eventually_gt_atTop 0)).exists
  have htend : Tendsto (fun n => M * (m * diff (act π z) z n)) U (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (Near.scale_zero (r := (m : ℝ)) hi).const_mul M
  filter_upwards [hm, (tendsto_order.mp htend).2 _ (half_pos hε)] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_sub_comm]
  apply lt_of_le_of_lt (abs_sub_le _ (𝔼 x, z n x * shifts π f m n x) _)
  have he := (expect_product_sub (shifts π f m n) (g n) (hz n)).trans
    (mul_le_mul_of_nonneg_left hn hz.nonneg)
  have he' := shift_tester (π n) hm' (z n) hf.nonneg (hf n)
  rw [abs_sub_comm] at he'
  simp only [mul_comm _ (z n _)] at he'
  change |(𝔼 x, z n x * f n x) - 𝔼 x, z n x * shifts π f m n x| ≤
    M * (m * diff (act π z) z n) at he'
  linarith only [he, he', hK, hn']
end
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.means (hp : Projects π f g) :
    Tendsto (fun n => mean g n - mean f n) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm, hm'⟩ := ((hp _ (half_pos hε)).and (eventually_gt_atTop 0)).exists
  filter_upwards [hm] with n hn
  rw [Real.dist_eq, sub_zero, abs_sub_comm]
  have h := (diff_means (shifts π f m) g n).trans hn
  simpa only [mean, shifts, shift_mean (π n) hm'] using h.trans_lt (half_lt_self hε)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.contraction {u v : Values Ω} (hp : Projects π f g)
    (hp' : Projects π u v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, diff g v n ≤ diff f u n + ε := by
  obtain ⟨m, hm, hm', hm0⟩ := ((hp _ (half_pos hε)).and
    ((hp' _ (half_pos hε)).and (eventually_gt_atTop 0))).exists
  filter_upwards [hm, hm'] with n hn hn'
  rw [diff_comm] at hn
  linarith only [hn, hn', diff_shifts π f u hm0 n, diff_triangle g (shifts π f m) v n,
    diff_triangle (shifts π f m) (shifts π u m) v n]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.transverse (hp : Projects π f g) (hi : Invariant σ f)
    (hc : ∀ n, Commute (π n) (σ n)) : Invariant σ g := by
  apply Approaches.invariant hp
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h : act σ (shifts π f 0) = shifts π f 0 := by
      funext n x
      simp only [act, shifts, shift_zero]
    rw [Invariant, h]
    exact Near.refl _
  have h : act σ (shifts π f j) = shifts π (act σ f) j := by
    funext n x
    unfold act shifts shift
    apply expect_congr rfl
    intro k _
    exact congrArg (f n) (congrArg (fun τ : Equiv.Perm (Ω n) => τ x) ((hc n).pow_left k).eq)
  rw [Invariant, h]
  exact squeeze_zero (diff_nonneg _ _) (diff_shifts π _ _ hj) hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.square {z : Values Ω} (hp : Projects π f g) (hq : Projects σ g z) :
    Approaches (fun j => shifts σ (shifts π f j) j) z := by
  intro ε hε
  filter_upwards [hp _ (half_pos hε), hq _ (half_pos hε), eventually_gt_atTop 0] with j hj hj' hj0
  filter_upwards [hj, hj'] with n hn hn'
  apply (diff_triangle _ (shifts σ g j) _ n).trans
  exact (add_le_add ((diff_shifts _ _ _ hj0 _).trans hn) hn').trans (by linarith)
end Arrays
end OrchardTriple.FiniteRank
end
end SourceFiniteProjection
section SourceFiniteMaximal
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Arrays
open Average
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Controlled (F : ℕ → Values Ω) (g : Values Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ k : ℕ, ∀ᶠ n in U,
    ∃ E : Ω n → ℝ, (∀ x, 0 ≤ E x) ∧ (𝔼 x, E x) ≤ ε ∧
      ∀ j : ℕ, m ≤ j → j ≤ k → ∀ x, |F j n x - g n x| ≤ E x
variable {π σ : Perms Ω} {f g h : Values Ω} {M : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem envelope {F : ℕ → Values Ω} (h : ∀ j : ℕ, 0 < j → Near (F j) g)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ n in U, ∃ E : Ω n → ℝ, (∀ x, 0 ≤ E x) ∧ (𝔼 x, E x) ≤ ε ∧
      ∀ j : ℕ, 0 < j → j ≤ k → ∀ x, |F j n x - g n x| ≤ E x := by
  induction k generalizing ε with
  | zero =>
    filter_upwards with n
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
    · simpa only [Finset.expect, sum_const_zero, smul_zero] using hε.le
    · intro j hj hj'
      omega
  | succ k ih =>
    filter_upwards [ih (half_pos hε), (h (k+1) (by omega)).eventually (half_pos hε)]
      with n hn hn'
    obtain ⟨E, hE, hmean, hbound⟩ := hn
    refine ⟨fun x => E x + |F (k+1) n x - g n x|, fun x => add_nonneg (hE x) (abs_nonneg _), ?_, ?_⟩
    · rw [expect_add_distrib]
      exact (add_le_add hmean hn').trans (by linarith)
    · intro j hj hj' x
      by_cases h : j = k+1
      · rw [h]
        exact le_add_of_nonneg_left (hE x)
      · exact (hbound j hj (by omega) x).trans (le_add_of_nonneg_right (abs_nonneg _))
section
variable [∀ n, Nonempty (Ω n)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.controlled (hp : Projects π f g) (hf : Bounded f M) (hg : Bounded g M) :
    Controlled (shifts π f) g := by
  intro ε hε
  have he : 0 < ε/4 := by linarith
  have hM := hf.nonneg
  obtain ⟨t, ht, ht'⟩ := small_mul he (2*M/(ε/4))
  obtain ⟨s, hs, hs0⟩ := ((hp t ht).and (eventually_gt_atTop 0)).exists
  have htend : Tendsto (fun j : ℕ => 2*M*s/j) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (((tendsto_order.mp htend).2 _ he).and (eventually_gt_atTop 0))
  refine ⟨m, ?_⟩
  intro k
  filter_upwards [hs, envelope (F := shifts π g) (fun _ hj =>
      (hp.invariant hf).average hj) he k] with n hn hn'
  obtain ⟨E, hE, hmean, hbound⟩ := hn'
  let d := fun x => |shifts π f s n x - g n x|
  have hd (x) : 0 ≤ d x := abs_nonneg _
  have hb (x) : d x ≤ 2*M := by
    exact (abs_sub _ _).trans ((add_le_add (hf.average hM π s n x) (hg n x)).trans (by linarith))
  refine ⟨fun x => ε/4 + maximal (π n) k d x + E x, ?_, ?_, ?_⟩
  · intro x
    exact add_nonneg (add_nonneg he.le (maximal_nonneg _ _ _ _)) (hE x)
  · rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const]
    have h' := (maximal_L1 (π n) k (by positivity) hd hb he).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (by positivity)))
    linarith only [h', hmean, ht']
  · intro j hj hj' x
    obtain ⟨hjs, hj0⟩ := hm j hj
    have h₁ : |shifts π f j n x - shift (π n) j (shifts π f s n) x| ≤ ε/4 := by
      rw [abs_sub_comm]
      exact (shift_twice _ j hs0 hM (hf n) _).trans hjs.le
    have h₂ : |shift (π n) j (shifts π f s n) x - shifts π g j n x| ≤ maximal (π n) k d x := by
      change |shift (π n) j _ _ - shift (π n) j _ _| ≤ _
      rw [← shift_sub]
      exact (shift_abs_le _ _ _ _).trans (le_maximal (π n) hj' d x)
    exact (abs_sub_le _ (shifts π g j n x) _).trans
      (add_le_add ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)) (hbound _ hj0 hj' x))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Controlled.compose {F : ℕ → Values Ω} (hF : Controlled F g)
    (hb : ∀ j, Bounded (F j) M) (hg : Bounded g M) (hh : Controlled (shifts σ g) h) :
    Controlled (fun j => shifts σ (F j) j) h := by
  intro ε hε
  have he : 0 < ε/3 := by linarith
  have hM := hg.nonneg
  obtain ⟨t, ht, ht'⟩ := small_mul he (2*M/(ε/3))
  obtain ⟨m, hm⟩ := hF t ht
  obtain ⟨l, hl⟩ := hh _ he
  refine ⟨max m l, ?_⟩
  intro k
  filter_upwards [hm k, hl k] with n hn hn'
  obtain ⟨E, hE, hmean, hbound⟩ := hn
  obtain ⟨D, hD, hmean', hbound'⟩ := hn'
  let d := fun x => min (E x) (2*M)
  have hd (x) : 0 ≤ d x := le_min (hE x) (by positivity)
  have hc : (𝔼 x, d x) ≤ t := (expect_le_expect (fun _ _ => min_le_left _ _)).trans hmean
  refine ⟨fun x => maximal (σ n) k d x + D x, ?_, ?_, ?_⟩
  · exact fun x => add_nonneg (maximal_nonneg _ _ _ _) (hD x)
  · rw [expect_add_distrib]
    have h' := (maximal_L1 (σ n) k (M := 2*M) (by positivity) hd
      (fun _ => min_le_right _ _) he).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity)))
    linarith only [h', hmean', ht']
  · intro j hj hj' x
    obtain ⟨hmj, hlj⟩ := max_le_iff.mp hj
    apply (abs_sub_le _ (shifts σ g j n x) _).trans
    apply add_le_add _ (hbound' j hlj hj' x)
    unfold shifts
    rw [← shift_sub]
    apply (shift_abs_le _ _ _ _).trans
    apply le_trans _ (le_maximal (σ n) hj' d x)
    apply shift_le
    intro y
    exact le_min (hbound j hmj hj' y) ((abs_sub _ _).trans
      ((add_le_add (hb j n y) (hg n y)).trans (by linarith)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Projects.controlled_square (hp : Projects π f g) (hq : Projects σ g h)
    (hf : Bounded f M) (hg : Bounded g M) (hh : Bounded h M) :
    Controlled (fun j => shifts σ (shifts π f j) j) h :=
  (hp.controlled hf hg).compose (hf.average hf.nonneg π) hg (hq.controlled hg hh)
end
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gate (p : Prop) : ℝ := if p then 1 else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def freq {α : Type*} [Fintype α] (p : α → Prop) : ℝ := 𝔼 x, gate (p x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gate_nonneg (p : Prop) : 0 ≤ gate p := by unfold gate; split <;> norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gate_le (p : Prop) : gate p ≤ 1 := by unfold gate; split <;> norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gate_of {p : Prop} (hp : p) : gate p = 1 := if_pos hp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gate_of_not {p : Prop} (hp : ¬ p) : gate p = 0 := if_neg hp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gate_mono {p q : Prop} (h : p → q) : gate p ≤ gate q := by
  by_cases hp : p
  · rw [gate_of hp, gate_of (h hp)]
  · rw [gate_of_not hp]
    exact gate_nonneg _
section
variable {α ι : Type*} [Fintype α] {p q : α → Prop}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_nonneg (p : α → Prop) : 0 ≤ freq p :=
  expect_nonneg fun _ _ => gate_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_le [Nonempty α] (p : α → Prop) : freq p ≤ 1 :=
  expect_le univ_nonempty fun _ _ => gate_le _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_mono (h : ∀ x, p x → q x) : freq p ≤ freq q :=
  expect_le_expect fun x _ => gate_mono (h x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_or (p q : α → Prop) :
    freq (fun x => p x ∨ q x) ≤ freq p + freq q := by
  unfold freq
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases h : p x ∨ q x
  · rw [gate_of h]
    rcases h with hp | hq
    · rw [gate_of hp]
      exact le_add_of_nonneg_right (gate_nonneg _)
    · rw [gate_of hq]
      exact le_add_of_nonneg_left (gate_nonneg _)
  · rw [gate_of_not h]
    exact add_nonneg (gate_nonneg _) (gate_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_union (S : Finset ι) (p : ι → α → Prop) :
    freq (fun x => ∃ j ∈ S, p j x) ≤ ∑ j ∈ S, freq (p j) := by
  induction S using Finset.induction_on with
  | empty => simp [freq, gate, Finset.expect]
  | insert j S hj ih =>
    rw [sum_insert hj]
    apply le_trans _ (add_le_add le_rfl ih)
    apply le_trans _ (freq_or _ _)
    apply freq_mono
    rintro x ⟨i, hi, hp⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact .inl hp
    · exact .inr ⟨_, hi, hp⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_markov {f : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, p x → t ≤ f x) :
    freq p ≤ (𝔼 x, f x) / t := by
  rw [le_div_iff₀ ht, freq, expect_mul]
  apply expect_le_expect
  intro x _
  by_cases hp : p x
  · rw [gate_of hp, one_mul]
    exact h x hp
  · rw [gate_of_not hp, zero_mul]
    exact hf x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_maximal (π : Equiv.Perm α) (K : ℕ) {f : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x, 0 ≤ f x) :
    freq (fun x => t < maximal π K f x) ≤ (𝔼 x, f x) / t := by
  rw [le_div_iff₀ ht, freq, expect_mul]
  simpa only [gate, ite_mul, one_mul, zero_mul] using maximal_weak π K hf ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem freq_iterates (π : Equiv.Perm α) (K : ℕ) (p : α → Prop) :
    freq (fun x => ∃ j ∈ range K, p ((π ^ j) x)) ≤ K * freq p := by
  apply (freq_union (range K) (fun j x => p ((π ^ j) x))).trans
  have he (j : ℕ) : freq (fun x => p ((π ^ j) x)) = freq p :=
    perm_mean (π ^ j) (fun x => gate (p x))
  simp only [he, sum_const, card_range, nsmul_eq_mul, le_refl]
end
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Profile (F : ℕ → Values Ω) (g : Values Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, ∀ k : ℕ, ∀ᶠ n in U,
    freq (fun x => ∃ j : ℕ, m ≤ j ∧ j ≤ k ∧ ε < |F j n x - g n x|) ≤ δ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Controlled.profile {F : ℕ → Values Ω} (h : Controlled F g) : Profile F g := by
  intro ε hε δ hδ
  obtain ⟨m, hm⟩ := h (δ*ε) (by positivity)
  refine ⟨m, ?_⟩
  intro k
  filter_upwards [hm k] with n hn
  obtain ⟨E, hE, hmean, hbound⟩ := hn
  apply le_trans _ ((div_le_iff₀ hε).mpr hmean)
  apply freq_markov hε hE
  rintro x ⟨j, hj, hj', hx⟩
  exact hx.le.trans (hbound j hj hj' x)
end Arrays
end OrchardTriple.FiniteRank
end
end SourceFiniteMaximal
section SourceFiniteGraph
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def port (F : Family) (r : Fin 3) (z : (EuclideanSpace ℝ (Fin 2))) : (EuclideanSpace ℝ (Fin 2)) := F.mark z r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure GraphPatch (F : Family) (L a : ℝ) where
  one_le : 1 ≤ L
  pos : 0 < a
  small : a ≤ 1
  labels : Finset (EuclideanSpace ℝ (Fin 2))
  subset : labels ⊆ F.points
  loc : (EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ
  inj : Set.InjOn loc ↑F.centers
  horiz : ∀ z ∈ F.centers, |(loc z).1| ≤ 1
  graph : (EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ
  slope : (EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ
  height_bound : ∀ i ∈ labels, ∀ x : ℝ, |x| ≤ 1 → |graph i x| ≤ L
  slope_bound : ∀ i ∈ labels, ∀ x : ℝ, |x| ≤ 1 → |slope i x| ≤ L
  slope_lip : ∀ i ∈ labels, ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
    |slope i y - slope i x| ≤ L * |y - x|
  taylor : ∀ i ∈ labels, ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
    |graph i y - graph i x - slope i x * (y - x)| ≤ L * (y - x)^2
  through : ∀ z ∈ F.centers, ∀ r : Fin 3,
    port F r z ∈ labels ∧ graph (port F r z) (loc z).1 = (loc z).2
  transverse : ∀ z ∈ F.centers, ∀ w ∈ F.centers, ∀ r s : Fin 3, r ≠ s →
    a ≤ |slope (port F r z) (loc z).1 - slope (port F s w) (loc w).1|
  pair : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j →
    ∀ T : Finset ℝ, (∀ x ∈ T, |x| ≤ 1 ∧ graph i x = graph j x) → T.card ≤ 2
end OrchardTriple.FiniteRank
end
end SourceFiniteGraph
section SourceFiniteRank
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def step (x : ℝ) : ℝ := if x < 0 then 0 else if x = 0 then 1 / 2 else 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem step_zero : step 0 = 1 / 2 := by simp [step]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_bounds (x : ℝ) : 0 ≤ step x ∧ step x ≤ 1 := by
  unfold step
  split_ifs <;> norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_mono : Monotone step := by
  intro x y h
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [step, if_pos hx]
    exact (step_bounds y).1
  · subst x
    rcases h.eq_or_lt with he | hy
    · rw [he]
    · rw [step_zero, step, if_neg hy.not_gt, if_neg hy.ne']
      norm_num
  · have hy := hx.trans_le h
    rw [step, if_neg hx.not_gt, if_neg hx.ne', step, if_neg hy.not_gt, if_neg hy.ne']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_prod (x y : ℝ) : 0 ≤ (step y - step x) * (y - x) := by
  rcases le_total x y with h | h
  · exact mul_nonneg (sub_nonneg.mpr (step_mono h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (step_mono h)) (sub_nonpos.mpr h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_at_zero (y : ℝ) : (step y - step 0) * (y - 0) = |y| / 2 := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [abs_of_neg h, step_zero, step, if_pos h]
    ring
  · subst y
    simp
  · rw [abs_of_pos h, step_zero, step, if_neg h.not_gt, if_neg h.ne']
    ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def chord (u v p q : ℝ × ℝ) : ℝ :=
  (v.1 - u.1) * (q.1 - p.1) + (v.2 - u.2) * (q.2 - p.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gap (p q : ℝ × ℝ) : ℝ := |q.1 - p.1| + |q.2 - p.2|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gap_nonneg (p q : ℝ × ℝ) : 0 ≤ gap p q := by
  unfold gap
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gap_pos {p q : ℝ × ℝ} (h : p ≠ q) : 0 < gap p q := by
  unfold gap
  by_cases h₁ : q.1 = p.1
  · have h₂ : q.2 ≠ p.2 := fun h₂ => h (Prod.ext h₁.symm h₂.symm)
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr h₂))
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr h₁)) (abs_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chord_le_gap (u v p q : ℝ × ℝ) : chord u v p q ≤ gap u v * gap p q := by
  unfold chord gap
  have one := le_abs_self ((v.1 - u.1) * (q.1 - p.1))
  have two := le_abs_self ((v.2 - u.2) * (q.2 - p.2))
  rw [abs_mul] at one two
  linarith only [one, two, mul_nonneg (abs_nonneg (v.1 - u.1)) (abs_nonneg (q.2 - p.2)),
    mul_nonneg (abs_nonneg (v.2 - u.2)) (abs_nonneg (q.1 - p.1))]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def drift (L : ℝ) : ℝ := 5 * (L + 1)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sep (L a : ℝ) : ℝ := a / (4 * (L + 2))
namespace GraphPatch
variable {F : Family} {L a : ℝ} (P : GraphPatch F L a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def n : ℝ := P.labels.card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem n_nonneg : 0 ≤ P.n := Nat.cast_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include P in
theorem L_pos : 0 < L := lt_of_lt_of_le zero_lt_one P.one_le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include P in
theorem sep_pos : 0 < sep L a := by
  have := P.pos
  have := P.L_pos
  unfold sep
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def residual (i : (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) := p.2 - P.graph i p.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def alpha (i : (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) := step (P.residual i p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rank (p : ℝ × ℝ) : ℝ × ℝ :=
  (drift L * P.n * p.1 - ∑ i ∈ P.labels, P.alpha i p * P.slope i p.1,
   P.n * p.2 + ∑ i ∈ P.labels, P.alpha i p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gain (i : (EuclideanSpace ℝ (Fin 2))) (p q : ℝ × ℝ) : ℝ :=
  (P.alpha i q - P.alpha i p) * (P.residual i q - P.residual i p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gain_nonneg (i : (EuclideanSpace ℝ (Fin 2))) (p q : ℝ × ℝ) : 0 ≤ P.gain i p q := step_prod _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gain_hit {i : (EuclideanSpace ℝ (Fin 2))} {p : ℝ × ℝ} (hp : P.graph i p.1 = p.2) (q : ℝ × ℝ) :
    P.gain i p q = |P.residual i q| / 2 := by
  have he : P.residual i p = 0 := sub_eq_zero.mpr hp.symm
  unfold gain alpha
  rw [he, step_at_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def term (i : (EuclideanSpace ℝ (Fin 2))) (p q : ℝ × ℝ) : ℝ :=
  (P.alpha i q - P.alpha i p) * (q.2 - p.2) -
  (P.alpha i q * P.slope i q.1 - P.alpha i p * P.slope i p.1) * (q.1 - p.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem term_lower (i : (EuclideanSpace ℝ (Fin 2))) (hi : i ∈ P.labels)
    (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) :
    P.gain i p q - 2 * L * (q.1 - p.1)^2 ≤ P.term i p q := by
  have ha : |P.alpha i q - P.alpha i p| ≤ 1 := by
    unfold alpha
    obtain ⟨hb, hc⟩ := step_bounds (P.residual i q)
    obtain ⟨hd, he⟩ := step_bounds (P.residual i p)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |P.alpha i q| ≤ 1 := by
    unfold alpha
    rcases step_bounds (P.residual i q) with ⟨hb, hc⟩
    rwa [abs_of_nonneg hb]
  have h₁ : |(P.alpha i q - P.alpha i p) *
      (P.graph i q.1 - P.graph i p.1 - P.slope i p.1 * (q.1 - p.1))| ≤
      L * (q.1 - p.1)^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (P.taylor i hi _ _ hp hq)
  have h₂ : |P.alpha i q * ((P.slope i q.1 - P.slope i p.1) * (q.1 - p.1))| ≤
      L * (q.1 - p.1)^2 := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) hb).trans
    rw [abs_mul, ← sq_abs (q.1 - p.1), sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (P.slope_lip i hi _ _ hp hq) (abs_nonneg _)
  unfold term gain residual
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chord_rank (p q : ℝ × ℝ) :
    chord (P.rank p) (P.rank q) p q =
      drift L * P.n * (q.1 - p.1)^2 + P.n * (q.2 - p.2)^2 +
      ∑ i ∈ P.labels, P.term i p q := by
  simp only [chord, rank, term, sum_sub_distrib, ← sum_mul]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chord_lower (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) :
    (drift L - 2 * L) * P.n * (q.1 - p.1)^2 + P.n * (q.2 - p.2)^2 +
      ∑ i ∈ P.labels, P.gain i p q ≤ chord (P.rank p) (P.rank q) p q := by
  rw [P.chord_rank]
  have hs := sum_le_sum (s := P.labels) (fun i hi => P.term_lower i hi p q hp hq)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
  unfold n
  linarith only [hs]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem strong (p q : ℝ × ℝ) (hp : |p.1| ≤ 1) (hq : |q.1| ≤ 1) :
    P.n * ((q.1 - p.1)^2 + (q.2 - p.2)^2) ≤ chord (P.rank p) (P.rank q) p q := by
  apply le_trans _ (P.chord_lower p q hp hq)
  have hl := P.one_le
  have h : 0 ≤ drift L - 2 * L - 1 := by unfold drift; nlinarith [sq_nonneg L]
  have hg := sum_nonneg (s := P.labels) fun i _ => P.gain_nonneg i p q
  linarith only [mul_nonneg (mul_nonneg h P.n_nonneg) (sq_nonneg (q.1 - p.1)), hg]

end GraphPatch
end OrchardTriple.FiniteRank
end
end SourceFiniteRank
end
end
