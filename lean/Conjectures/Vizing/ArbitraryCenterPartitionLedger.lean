import Conjectures.Vizing.PackingPairingCompletion

open Finset

private theorem ledger_count {α β : Type} [Fintype β]
    (U : Finset α) (R : α → Finset β) (x : β → ℝ) :
    (by
      classical
      exact (∑ a ∈ U, ∑ b ∈ R a, x b) =
        ∑ b, ((U.filter fun a => b ∈ R a).card : ℝ) * x b) := by
  classical
  calc
    _ = ∑ a ∈ U, ∑ b : β, if b ∈ R a then x b else 0 := by
      apply sum_congr rfl
      intro a _
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← sum_filter,sum_const,nsmul_eq_mul]

private theorem ledger_both {α β : Type} [Fintype α]
    (I : Finset β) (F : β → Finset α) :
    (by
      classical
      exact (∑ a : α, ((I.filter fun i => a ∈ F i).card : ℝ)) =
        ∑ i ∈ I, ((F i).card : ℝ)) := by
  classical
  simpa using (ledger_count I F fun _ => 1).symm

private theorem ledger_excess {W : Type} [Fintype W]
    (Q : Finset W) (N : W → Finset W) (hs : ∀ x y, y ∈ N x ↔ x ∈ N y) (w : W → ℝ) :
    (by
      classical
      exact (∑ h ∈ Q, ∑ j ∈ N h, w j) =
        (∑ j ∈ Q.biUnion N, w j) + ∑ j, (((Q ∩ N j).card - 1 : ℕ) : ℝ) * w j) := by
  classical
  rw [ledger_count]
  have hu : (∑ j ∈ Q.biUnion N, w j) =
      ∑ j, if j ∈ Q.biUnion N then w j else 0 := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp
  rw [hu, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  have hf : Q.filter (fun h => j ∈ N h) = Q ∩ N j := by
    ext h
    rw [mem_filter,mem_inter,hs h j]
  rw [hf]
  by_cases hj : j ∈ Q.biUnion N
  · obtain ⟨h,hh,hm⟩ := mem_biUnion.mp hj
    have hpos := card_pos.mpr (show (Q ∩ N j).Nonempty from
      ⟨h,mem_inter.mpr ⟨hh,(hs h j).mp hm⟩⟩)
    rw [ite_eq_left hj,Nat.cast_sub hpos,Nat.cast_one]
    ring
  · have he : Q ∩ N j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro h hh
      obtain ⟨ha,hb⟩ := mem_inter.mp hh
      exact hj (mem_biUnion.mpr ⟨h,ha,(hs h j).mpr hb⟩)
    simp [he,hj]

private theorem ledger_total {V W : Type} [Fintype V] [Fintype W] (D : Finset (V × W)) :
    (by
      classical
      exact (∑ h : W, ((univ.filter fun g : V => (g,h) ∈ D).card : ℝ)) =
        (D.card : ℝ)) := by
  classical
  have h : ∑ h : W, (univ.filter fun g : V => (g,h) ∈ D).card = D.card := by
    calc
      _ = ∑ p : V × W, if p ∈ D then 1 else 0 := by
        simp only [Finset.card_filter,Fintype.sum_prod_type]
        rw [sum_comm]
      _ = _ := by rw [← sum_filter]; simp
  exact_mod_cast h

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 6000 in
theorem Conjectures.Vizing.ArbitraryCenterPartitionLedger : (by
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
    ∀ γ : Finset V → ℕ,
    (∀ R, IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S R} (γ R)) →
    let δ := fun R : Finset V => (R.card : ℝ) + (u : ℝ) - 2 * (γ R : ℝ)
    let r := (Q.card : ℝ)
    let e := ∑ h ∈ Q, E h
    let j := ∑ h ∈ Q, J h
    let ω := ∑ h : W, (((Q ∩ NH h).card - 1 : ℕ) : ℝ) * x h
    let B₀ := (2 * (k : ℝ) - (u : ℝ)) * Δ +
      (∑ g : V, (K g + 2 * L g)) + ∑ i ∈ I, δ (F i)
    (∀ h, 0 ≤ E h ∧ 0 ≤ J h) ∧
    3*M - r*(k : ℝ) - (l : ℝ)*(2*(k : ℝ)-(u : ℝ)) =
      e + j - 2*ω + B₀ +
        2 * (∑ i ∈ I, (((X i).card : ℝ) + (γ (F i) : ℝ) - (k : ℝ))) ∧
    (packH Q →
      e + j + B₀ ≤ 3*M - r*(k : ℝ) - (l : ℝ)*(2*(k : ℝ)-(u : ℝ)) ∧
      (∑ h ∈ Q, x h) = r*((k : ℝ)-(u : ℝ)) - e + j ∧
      (∑ h ∈ B, x h) = r*(u : ℝ) + 2*e - j ∧
      (∑ h ∈ Z, x h) = M - r*(k : ℝ) - e)) := by
  classical
  intro V W _ _ _ _ G H D hdom NG NH covG covH packG packH k l u v hg _ hu _
    n M d p q t A T x y U E J Est Sst Q B Z I π _ _ _ _
    Δ X F m c a b z K L γ hγ δ r e j ω B₀
  have hN (i j : W) : j ∈ NH i ↔ i ∈ NH j := by
    simp only [NH,mem_filter,mem_univ,true_and]
    exact or_congr eq_comm (H.adj_comm j i)
  have hn (i : W) : i ∈ NH i := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  have pair (A' B' : Finset V)
      (h : ∀ w, (∃ a' ∈ A', a' = w ∨ G.Adj a' w) ∨ w ∈ B') :
      2 * k ≤ 2 * A'.card + B'.card + u := by
    refine (Conjectures.Vizing.PackingPairingCompletion V G).2 A' B' k u hg ?_ h
    constructor
    · obtain ⟨P,hP,hpack⟩ := hu.1
      refine ⟨P,subset_univ _,hP,?_⟩
      intro i hi j hj hij hbad
      obtain ⟨w,h₁,h₂⟩ := hbad
      exact disjoint_left.mp (hpack i hi j hj hij)
        (mem_filter.mpr ⟨mem_univ w,h₁⟩) (mem_filter.mpr ⟨mem_univ w,h₂⟩)
    · rintro _ ⟨P,_,hP,hpack⟩
      refine hu.2 ⟨P,hP,?_⟩
      intro i hi j hj hij
      exact disjoint_left.mpr (fun w h₁ h₂ =>
        hpack i hi j hj hij ⟨w,(mem_filter.mp h₁).2,(mem_filter.mp h₂).2⟩)
  have positive (h : W) : 0 ≤ E h ∧ 0 ≤ J h := by
    let Y := (NH h).erase h
    let R := Y.biUnion A
    have hs (g : V) : (∃ w ∈ A h, w = g ∨ G.Adj w g) ∨ g ∈ R := by
      obtain ⟨⟨w,z⟩,hw,hrel⟩ := hdom (g,h)
      have ha : w ∈ A z := mem_filter.mpr ⟨mem_univ _,hw⟩
      rcases hrel with he|he
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact Or.inl ⟨_,ha,Or.inl rfl⟩
      rcases SimpleGraph.boxProd_adj.mp he with ⟨hadj,he'⟩|⟨hadj,he'⟩
      · change z = h at he'
        subst z
        exact Or.inl ⟨_,ha,Or.inr hadj⟩
      · change w = g at he'
        change H.Adj z h at hadj
        subst w
        exact Or.inr (mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨hadj.ne,
          mem_filter.mpr ⟨mem_univ _,Or.inr hadj⟩⟩,ha⟩)
    have h₁ : k ≤ (A h).card + R.card := by
      refine le_trans (hg.2 (show (A h ∪ R).card ∈ _ from ⟨A h ∪ R,rfl,?_⟩))
        (card_union_le _ _)
      intro w _
      rcases hs w with ⟨i,hi,hi'⟩|hw
      · exact ⟨i,mem_union_left _ hi,hi'⟩
      · exact ⟨w,mem_union_right _ hw,Or.inl rfl⟩
    have h₂ := pair (A h) R hs
    have hc : R.card ≤ ∑ j ∈ Y, (A j).card := card_biUnion_le
    have hsum : (∑ j ∈ Y, (A j).card) + (A h).card = ∑ j ∈ NH h, (A j).card :=
      sum_erase_add _ (fun j => (A j).card) (hn h)
    have hk : (k:ℝ) ≤ ∑ j ∈ NH h, x j := by
      dsimp only [x]
      exact_mod_cast (show k ≤ ∑ j ∈ NH h, (A j).card by omega)
    have hk' : 2 * (k:ℝ) ≤ (∑ j ∈ NH h, x j) + x h + u := by
      dsimp only [x]
      exact_mod_cast (show 2*k ≤ (∑ j ∈ NH h, (A j).card) + (A h).card + u by omega)
    dsimp only [J,E]
    constructor <;> linarith only [hk,hk']
  have sup (i : W) : (k:ℝ) ≤ ((X i).card:ℝ) + γ (F i) := by
    obtain ⟨C,hC,hcov⟩ := (hγ (F i)).1
    have hcover : covG (X i ∪ C) univ := by
      intro w _
      by_cases hh : w ∈ (X i).biUnion NG
      · obtain ⟨g,hg',hw⟩ := mem_biUnion.mp hh
        exact ⟨g,mem_union_left _ hg',Or.imp Eq.symm SimpleGraph.Adj.symm (mem_filter.mp hw).2⟩
      · obtain ⟨g,hg',hw⟩ := hcov w (mem_sdiff.mpr ⟨mem_univ _,hh⟩)
        exact ⟨g,mem_union_right _ hg',hw⟩
    have hk : k ≤ (X i).card + C.card := (hg.2 ⟨X i ∪ C,rfl,hcover⟩).trans (card_union_le _ _)
    rw [←hC]
    exact_mod_cast hk
  have hcols : ∑ h, x h = M := ledger_total D
  have hrows (R : Finset W) :
      (∑ g : V, ((T g ∩ R).card : ℝ)) = ∑ h ∈ R, x h := by
    have he (g : V) : T g ∩ R = R.filter fun h => g ∈ A h := by
      ext w
      simp only [mem_inter,T,A,mem_filter,mem_univ,true_and,and_comm]
    simp only [he]
    exact ledger_both R A
  have htot : ∑ g, y g = M := by
    have h := hrows univ
    simp only [inter_univ] at h
    exact h.trans hcols
  have hK : (∑ g, K g) = M - (∑ h ∈ Q, x h) - ∑ i ∈ I, ((F i).card : ℝ) := by
    simp only [K, sum_sub_distrib]
    rw [htot, show (∑ g, a g) = ∑ h ∈ Q, x h from hrows Q,
      show (∑ g, m g) = ∑ i ∈ I, ((F i).card : ℝ) from ledger_both I F]
  have hL : (∑ g, L g) = (∑ h ∈ Z, x h) - ∑ i ∈ I, ((X i).card : ℝ) := by
    simp only [L, sum_sub_distrib]
    rw [show (∑ g, z g) = ∑ h ∈ Z, x h from hrows Z,
      show (∑ g, c g) = ∑ i ∈ I, ((X i).card : ℝ) from ledger_both I X]
  have hsub : Q ⊆ Q.biUnion NH := fun h hh => mem_biUnion.mpr ⟨h,hh,hn h⟩
  have hsplit : (∑ h ∈ B, x h) + (∑ h ∈ Q, x h) = (∑ h ∈ Q.biUnion NH, x h) :=
    sum_sdiff hsub
  have hparts : (∑ h ∈ Z, x h) + (∑ h ∈ Q.biUnion NH, x h) = M :=
    (sum_sdiff (subset_univ (Q.biUnion NH))).trans hcols
  have he : e = (∑ h ∈ Q.biUnion NH, x h) + ω - r * k := by
    simp only [e,E,sum_sub_distrib, sum_const,nsmul_eq_mul]
    rw [ledger_excess Q NH hN x]
  have hj : j = e + (∑ h ∈ Q, x h) - r * k + r * u := by
    simp only [j,J,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rfl
  let C := ∑ i ∈ I, (((X i).card : ℝ) + (γ (F i) : ℝ) - (k : ℝ))
  have hextra : B₀ + 2*C = M - (∑ h ∈ Q, x h) + 2 * (∑ h ∈ Z, x h) +
      (2*(k:ℝ)-u)*(r-l) := by
    simp only [B₀,C,δ,Δ,r,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    rw [hK,hL]
    ring
  have hmain : 3*M - r*(k:ℝ) - (l:ℝ)*(2*(k:ℝ)-u) = e+j-2*ω+B₀+2*C := by
    linarith only [hextra,hparts,he,hj]
  refine ⟨positive,hmain,?_⟩
  intro hp
  have hw : ω = 0 := by
    refine sum_eq_zero ?_
    intro h _
    have hle : (Q ∩ NH h).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro i hi j hj'
      obtain ⟨hiQ,hih⟩ := mem_inter.mp hi
      obtain ⟨hjQ,hjh⟩ := mem_inter.mp hj'
      by_contra hne
      exact disjoint_left.mp (hp i hiQ j hjQ hne)
        ((hN i h).mpr hih) ((hN j h).mpr hjh)
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero,zero_mul]
  have hC : 0 ≤ C := sum_nonneg (fun i _ => sub_nonneg.mpr (sup i))
  exact ⟨by linarith only [hmain,hw,hC], by linarith only [hj],
    by linarith only [hsplit,he,hj,hw], by linarith only [hparts,he,hw]⟩
