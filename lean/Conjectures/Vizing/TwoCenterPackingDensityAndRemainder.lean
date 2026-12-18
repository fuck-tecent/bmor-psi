import Mathlib
import Conjectures.Vizing.OneEdgeDropAndPackingPairCompletion
import Conjectures.Vizing.MinimumDominationBlockReplacement
import Conjectures.Vizing.PackingColumnNeighborhoodCounts
import Conjectures.Vizing.PackingRemainderBlockCounts
import Conjectures.Vizing.SharpPackingProductCorrection

theorem Conjectures.Vizing.TwoCenterPackingDensityAndRemainder : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)) (x y : V),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
      fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
    let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
      fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
    let maxPack : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K q => IsGreatest {m : ℕ | ∃ S : Finset A, S.card = m ∧ pack K S} q
    let crit : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K k => ∀ u v : A, u ≠ v → ¬ K.Adj u v →
        minD (K ⊔ SimpleGraph.edge u v) Finset.univ (k - 1)
    minD G Finset.univ 4 → minD H Finset.univ h →
    cov (G.boxProd H) D Finset.univ →
    (∀ z : V, ¬ ((x = z ∨ G.Adj x z) ∧ (y = z ∨ G.Adj y z))) →
    ((∀ q : ℕ, maxPack H q → 10 * h ≤ 3 * D.card + 4 * q) ∧ 26 * h ≤ 9 * D.card) ∧
    (crit G 4 → (∀ P : Finset V, pack G P → P.card ≤ 2) →
      let R : Finset V := Finset.univ \ (N G x ∪ N G y)
      minD G R 2 ∧ (∀ r ∈ R, cov G (N G x) {r} ∨ cov G (N G y) {r}) ∧ ¬ cov G (N G x) {y})) := by
  classical
  intro V W _ _ _ _ G H h D x y cov minD N pack maxPack crit hg hh hd hxy
  have xy : x ≠ y := by
    intro he
    subst y
    exact hxy x ⟨Or.inl rfl, Or.inl rfl⟩
  have nxy : ¬ G.Adj x y := fun he => hxy y ⟨Or.inr he, Or.inl rfl⟩
  let P : Finset V := {x,y}
  have hPcard : P.card = 2 := by simp [P, xy]
  have hP : pack G P := by
    intro a ha b hb hab
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rintro ⟨z, hz, hz'⟩
      exact hxy z ⟨hz,hz'⟩
    · rintro ⟨z, hz, hz'⟩
      exact hxy z ⟨hz',hz⟩
    · exact (hab rfl).elim
  have max_exists : ∀ {A : Type} [Fintype A] (K : SimpleGraph A), ∃ q, maxPack K q := by
    intro A _ K
    let F : Finset (Finset A) := Finset.univ.filter (pack K)
    have hF : F.Nonempty := ⟨∅, by simp [F,pack]⟩
    obtain ⟨Q,hQ,hmax⟩ := Finset.exists_max_image F Finset.card hF
    refine ⟨Q.card, ⟨Q,rfl,(Finset.mem_filter.mp hQ).2⟩,?_⟩
    rintro _ ⟨S,rfl,hS⟩
    exact hmax S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩)
  have min_exists (T : Finset V) : ∃ s, minD G T s := by
    let L : Set ℕ := {m | ∃ S : Finset V, S.card = m ∧ cov G S T}
    have hL : L.Nonempty := ⟨T.card,T,rfl,fun v hv => ⟨v,hv,Or.inl rfl⟩⟩
    exact ⟨sInf L,Nat.sInf_mem hL,fun _ hm => Nat.sInf_le hm⟩
  have legacyPack : ∀ {A : Type} (K : SimpleGraph A) (S : Finset A),
      pack K S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        ¬ ∃ z : A, (z = u ∨ K.Adj z u) ∧ (z = v ∨ K.Adj z v) := by
    intro A K S
    simp only [pack, eq_comm, SimpleGraph.adj_comm]
  have legacyMax : ∀ {A : Type} [Fintype A] (K : SimpleGraph A) (q : ℕ), maxPack K q ↔
      IsGreatest {m : ℕ | ∃ S : Finset A, S ⊆ Finset.univ ∧ S.card = m ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
          ¬ ∃ z : A, (z = u ∨ K.Adj z u) ∧ (z = v ∨ K.Adj z v)} q := by
    intro A _ K q
    simp only [maxPack,Finset.subset_univ,true_and,← legacyPack]
  let R : Finset V := Finset.univ.filter (fun r => ¬ ∃ u ∈ P, u = r ∨ G.Adj u r)
  have hR : R = Finset.univ \ (N G x ∪ N G y) := by
    ext r
    simp [R,P,N,eq_comm,SimpleGraph.adj_comm]
  have density (q : ℕ) (hq : maxPack H q) : 10*h ≤ 3*D.card+4*q := by
    have hql : q ≤ h := by
      obtain ⟨S,hS,hScov⟩ := hh.1
      obtain ⟨Q,hQ,hQpack⟩ := hq.1
      have hits (r : W) (hr : r ∈ Q) : ∃ u ∈ S, u = r ∨ H.Adj u r :=
        hScov r (Finset.mem_univ _)
      choose f hf hfadj using hits
      have hle : Q.card ≤ S.card := by
        apply Finset.card_le_card_of_injOn (fun r => if hr : r ∈ Q then f r hr else r)
        · intro r hr
          change r ∈ Q at hr
          change (if hr : r ∈ Q then f r hr else r) ∈ S
          simpa only [dite_eq_left hr] using hf r hr
        · intro r hr t ht he
          change r ∈ Q at hr
          change t ∈ Q at ht
          have he' : f r hr = f t ht := by
            simpa only [dite_eq_left hr,dite_eq_left ht] using he
          by_contra ne
          apply hQpack r hr t ht ne
          refine ⟨f r hr, ?_, ?_⟩
          · exact (hfadj r hr).elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
          · rw [he']
            exact (hfadj t ht).elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
      omega
    have hc := Conjectures.Vizing.PackingColumnNeighborhoodCounts V W G H P D h q
      ((legacyPack G P).mp hP) hh ((legacyMax H q).mp hq) hd
    obtain ⟨s,hs⟩ := min_exists R
    obtain ⟨Q,hQcard,hQcov⟩ := hs.1
    have hQmin : minD G R Q.card := by simpa only [hQcard] using hs
    obtain ⟨π,hπ⟩ := (Conjectures.Vizing.MinimumDominationBlockReplacement V G R Q hQcov hQmin).1
    have hr := Conjectures.Vizing.PackingRemainderBlockCounts V W G H P D h q s
      ((legacyPack G P).mp hP) hh ((legacyMax H q).mp hq) hd hs Q π hQcov hQcard hπ
    have hsl : 2 ≤ s := by
      have hfull : cov G (P ∪ Q) Finset.univ := by
        intro r _
        by_cases hc : ∃ u ∈ P, u = r ∨ G.Adj u r
        · obtain ⟨u,hu,had⟩ := hc
          exact ⟨u,Finset.mem_union_left _ hu,had⟩
        · obtain ⟨u,hu,had⟩ := hQcov r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
          exact ⟨u,Finset.mem_union_right _ hu,had⟩
      have hlow := hg.2 ⟨P ∪ Q,rfl,hfull⟩
      have hup := Finset.card_union_le P Q
      omega
    let a := (D.filter (fun z => z.1 ∈ P)).card
    let b := (D.filter (fun z => z.1 ∉ P ∧ ∃ u ∈ P, G.Adj u z.1)).card
    let w := (D.filter (fun z => z.1 ∈ R)).card
    have ht : a+b+w = D.card := by
      have he : D.filter (fun z => z.1 ∉ P) =
          D.filter (fun z => z.1 ∉ P ∧ ∃ u ∈ P, G.Adj u z.1) ∪
          D.filter (fun z => z.1 ∈ R) := by
        ext z
        simp only [Finset.mem_filter,Finset.mem_union,R]
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨hz,hp⟩
          by_cases ha : ∃ u ∈ P, G.Adj u z.1
          · exact Or.inl ⟨hz,hp,ha⟩
          · refine Or.inr ⟨hz,?_⟩
            rintro ⟨u,hu,he|he⟩
            · exact hp (he ▸ hu)
            · exact ha ⟨u,hu,he⟩
        · rintro (⟨hz,hp,_⟩|⟨hz,hn⟩)
          · exact ⟨hz,hp⟩
          · exact ⟨hz,fun hp => hn ⟨z.1,hp,Or.inl rfl⟩⟩
      have dis : Disjoint (D.filter (fun z => z.1 ∉ P ∧ ∃ u ∈ P, G.Adj u z.1))
          (D.filter (fun z => z.1 ∈ R)) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        obtain ⟨u,hu,had⟩ := (Finset.mem_filter.mp hz).2.2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz').2).2 ⟨u,hu,Or.inr had⟩
      have hpart := Finset.card_filter_add_card_filter_not (s := D) (fun z : V × W => z.1 ∈ P)
      rw [he,Finset.card_union_of_disjoint dis] at hpart
      simpa only [a,b,w,Nat.add_assoc] using hpart
    change P.card*h ≤ a+b ∧ P.card*(2*h) ≤ 2*a+b+P.card*q at hc
    have hrow : s*(2*h) ≤ 3*w+b+s*q := hr.2.2.2
    rw [hPcard] at hc
    have hrow' : 4*h ≤ 3*w+b+2*q := by
      have hm := Nat.mul_le_mul_right (2*h-q) hsl
      have hs' : s*(2*h-q)+s*q = s*(2*h) := by
        rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : q ≤ 2*h)]
      have h2' : 2*(2*h-q)+2*q = 4*h := by omega
      omega
    omega
  obtain ⟨q,hq⟩ := max_exists H
  obtain ⟨u,hu⟩ := max_exists G
  have hu2 : 2 ≤ u := by
    have he := hu.2 ⟨P,rfl,hP⟩
    omega
  have sharpPack : ∀ {A : Type} [Fintype A] (K : SimpleGraph A) (S : Finset A),
      pack K S ↔ ∀ r ∈ S, ∀ t ∈ S, r ≠ t →
        Disjoint (Finset.univ.filter (fun z => z = r ∨ K.Adj z r))
          (Finset.univ.filter (fun z => z = t ∨ K.Adj z t)) := by
    intro A _ K S
    simp only [Finset.disjoint_left,Finset.mem_filter,Finset.mem_univ,true_and,pack]
    simp only [eq_comm,SimpleGraph.adj_comm,not_exists,not_and]
  have hsharp := Conjectures.Vizing.SharpPackingProductCorrection V W G H D
    (fun z => hd z (Finset.mem_univ _)) 4 h u q hg hh
    (by simpa only [maxPack,sharpPack] using hu)
    (by simpa only [maxPack,sharpPack] using hq)
  have hmult := Nat.mul_le_mul_right q hu2
  have hden := density q hq
  refine ⟨⟨density,by omega⟩,?_⟩
  intro hcrit hpack
  have hdrop := Conjectures.Vizing.OneEdgeDropAndPackingPairCompletion V G 4 (by omega) hg
  have hrest := (hdrop.2 x y xy nxy).2.2 (hcrit x y xy nxy)
  have hminR : minD G R 2 := by simpa only [R,P] using hrest.1
  rw [← hR]
  refine ⟨hminR,?_,?_⟩
  · intro r hr
    by_contra hn
    push Not at hn
    have hxr : ∀ z : V, ¬ ((x = z ∨ G.Adj x z) ∧ (r = z ∨ G.Adj r z)) := by
      intro z hz
      apply hn.1
      intro t ht
      have ht' : t = r := Finset.mem_singleton.mp ht
      subst t
      exact ⟨z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hz.1.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)⟩,
        hz.2.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)⟩
    have hyr : ∀ z : V, ¬ ((y = z ∨ G.Adj y z) ∧ (r = z ∨ G.Adj r z)) := by
      intro z hz
      apply hn.2
      intro t ht
      have ht' : t = r := Finset.mem_singleton.mp ht
      subst t
      exact ⟨z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hz.1.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)⟩,
        hz.2.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)⟩
    have xr : x ≠ r := by intro he; subst r; exact hxr x ⟨Or.inl rfl,Or.inl rfl⟩
    have yr : y ≠ r := by intro he; subst r; exact hyr y ⟨Or.inl rfl,Or.inl rfl⟩
    have hp3 : pack G {x,y,r} := by
      intro a ha b hb hab
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
      · exact (hab rfl).elim
      · rintro ⟨z,hz,hz'⟩; exact hxy z ⟨hz,hz'⟩
      · rintro ⟨z,hz,hz'⟩; exact hxr z ⟨hz,hz'⟩
      · rintro ⟨z,hz,hz'⟩; exact hxy z ⟨hz',hz⟩
      · exact (hab rfl).elim
      · rintro ⟨z,hz,hz'⟩; exact hyr z ⟨hz,hz'⟩
      · rintro ⟨z,hz,hz'⟩; exact hxr z ⟨hz',hz⟩
      · rintro ⟨z,hz,hz'⟩; exact hyr z ⟨hz',hz⟩
      · exact (hab rfl).elim
    have hbound := hpack {x,y,r} hp3
    have hc3 : ({x,y,r} : Finset V).card = 3 := by simp [xy,xr,yr]
    omega
  · intro hc
    obtain ⟨z,hz,he⟩ := hc y (Finset.mem_singleton_self _)
    exact hxy z ⟨(Finset.mem_filter.mp hz).2.elim
      (fun e => Or.inl e.symm) (fun e => Or.inr e.symm),
      he.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩

