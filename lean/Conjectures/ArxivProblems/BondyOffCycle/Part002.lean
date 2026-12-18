import Conjectures.ArxivProblems.BondyOffCycle.Part001

/- 来源：open-math-agents 及其贡献者；Apache-2.0。变更：拆分模块、公开内部引理名。 -/

section
namespace OMA.CycleLinkage

open SimpleGraph Finset OMA.BondyK

variable {V : Type*} [DecidableEq V] [Fintype V] {m : ℕ}

def terminalGraph (G : SimpleGraph V) (eligible : V → Fin m → Prop) :
    SimpleGraph (V ⊕ Fin m) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr j => eligible x j
    | .inr j, .inl x => eligible x j
    | .inr _, .inr _ => False
  symm := ⟨by rintro (x | i) (y | j) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (x | i) <;> first | exact G.loopless.irrefl x | exact id⟩

theorem freeTerminal (S : Finset (V ⊕ Fin m)) (hS : S.card < m) :
    ∃ j : Fin m, S.toLeft.card ≤ j.val ∧ Sum.inr j ∉ S := by
  have hcard := Finset.card_toLeft_add_card_toRight (u := S)
  let start : Fin m := ⟨S.toLeft.card, by omega⟩
  by_contra! h
  have sub : Ici start ⊆ S.toRight := by
    intro j hj
    exact mem_toRight.mpr (h j (show start ≤ j from mem_Ici.mp hj))
  have count := card_le_card sub
  simp [Fin.card_Ici, start] at count
  omega

variable {G : SimpleGraph V} {roots : Finset V}

def CutPaths (G : SimpleGraph V) (roots : Finset V) (eligible : V → Fin m → Prop) : Prop :=
  ∀ (S : Finset V) (j : Fin m), S.card ≤ j.val →
    ∃ (x y : V) (p : G.Walk x y), x ∈ roots ∧ eligible y j ∧
      ∀ z ∈ p.support, z ∉ S

theorem terminalSep {eligible : V → Fin m → Prop} (h : CutPaths G roots eligible)
    (S : Finset (V ⊕ Fin m))
    (hsep : Sep (terminalGraph G eligible) (roots.map .inl)
      ((univ : Finset (Fin m)).map .inr) S) : m ≤ S.card := by
  classical
  by_contra! hsmall
  obtain ⟨j, hj, hsurv⟩ := freeTerminal S hsmall
  obtain ⟨x, y, p, hx, hy, havoid⟩ := h S.toLeft j hj
  let l : List (V ⊕ Fin m) := p.support.map Sum.inl
  have head : l.head? = some (.inl x) := by
    dsimp only [l]
    rw [← p.cons_tail_support]
    rfl
  have last : l.getLast? = some (.inl y) := by simp [l, List.getLast?_eq_some_getLast p.support_ne_nil]
  have chain : (l ++ [Sum.inr j]).IsChain (terminalGraph G eligible).Adj := by
    apply List.isChain_append.mpr
    refine ⟨(List.isChain_map _).mpr p.isChain_adj_support, .singleton _, ?_⟩
    intro a ha b hb
    simp [last, Option.mem_def] at ha
    simp [Option.mem_def] at hb
    subst a b
    exact hy
  obtain ⟨z, hz, hzS⟩ := sep_chain hsep chain
    ⟨Sum.inl x, mem_map.mpr ⟨x, hx, rfl⟩, by simp [List.head?_append, head]⟩
    ⟨Sum.inr j, mem_map.mpr ⟨j, mem_univ _, rfl⟩, by simp⟩
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact havoid w hw (mem_toLeft.mpr hzS)
  · exact hsurv ((List.mem_singleton.mp hz) ▸ hzS)

theorem list_of_originals (l : List (V ⊕ Fin m))
    (h : ∀ j : Fin m, Sum.inr j ∉ l) : ∃ q : List V, l = q.map Sum.inl := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    obtain ⟨q, rfl⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    cases a with
    | inl x => exact ⟨x :: q, rfl⟩
    | inr j => exact (h j List.mem_cons_self).elim

theorem removeTerminal {eligible : V → Fin m → Prop} {l : List (V ⊕ Fin m)}
    (hp : ABP (terminalGraph G eligible) (roots.map .inl)
      ((univ : Finset (Fin m)).map .inr) l)
    (ht : ∀ z ∈ l.dropLast, z ∉ (univ : Finset (Fin m)).map .inr) :
    ∃ (x : V) (_ : x ∈ roots) (y : V) (j : Fin m) (p : G.Walk x y),
      p.IsPath ∧ eligible y j ∧ l = p.support.map Sum.inl ++ [Sum.inr j] := by
  obtain ⟨hnd, hc, ⟨_, hx, hh⟩, ⟨_, hj, hl⟩⟩ := hp
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hx
  obtain ⟨j, -, rfl⟩ := mem_map.mp hj
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp hl
  have originals (i : Fin m) : Sum.inr i ∉ l' := by
    intro hi
    exact ht _ (by simpa using hi) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  obtain ⟨q, rfl⟩ := list_of_originals l' originals
  have hn : q ≠ [] := by rintro rfl; simp at hh
  have hfirst : q.head hn = x := by
    rw [List.head?_append, List.head?_map, List.head?_eq_some_head hn] at hh
    simpa using hh
  have hchain := List.isChain_append.mp hc
  have chain : q.IsChain G.Adj := (List.isChain_map (R := (terminalGraph G eligible).Adj) (Sum.inl : V → V ⊕ Fin m)).mp hchain.1
  have hcost : eligible (q.getLast hn) j :=
    hchain.2.2 (.inl (q.getLast hn)) (by simp [List.getLast?_eq_some_getLast hn])
      (.inr j) (by simp)
  have simple : q.Nodup := ((List.nodup_append.mp hnd).1).of_map _
  subst x
  refine ⟨_, by simpa using hx, _, j, .ofSupport q hn chain, ?_, hcost, ?_⟩
  · simpa [Walk.isPath_def] using simple
  · simp

theorem simultaneousPaths (root : Fin m ↪ V) (eligible : V → Fin m → Prop)
    (cut : CutPaths G (univ.map root) eligible) :
    ∃ (σ : Equiv.Perm (Fin m)) (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      ∀ i, eligible (tip i) (σ i) := by
  classical
  obtain ⟨L, hL, separate⟩ := menger_trim (G := terminalGraph G eligible)
    ((univ.map root).map .inl) ((univ : Finset (Fin m)).map .inr) m (terminalSep cut)
  have unpack (i : Fin m) := removeTerminal (hL i).1 (hL i).2.2
  choose x hx y slot p hs he hl using unpack
  have idx (i : Fin m) : ∃ j : Fin m, x i = root j := by
    obtain ⟨j, -, h⟩ := mem_map.mp (hx i)
    exact ⟨j, h.symm⟩
  choose idx hi using idx
  have leftmem (i : Fin m) (z : V) (hz : z ∈ (p i).support) : Sum.inl z ∈ L i := by
    rw [hl]; exact List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  have rightmem (i : Fin m) : Sum.inr (slot i) ∈ L i := by simp [hl i]
  have inj : Function.Injective idx := by
    intro i j hij
    by_contra hne
    apply separate i j hne _ (leftmem i _ (p i).start_mem_support)
    have ex : x i = x j := (hi i).trans ((congrArg root hij).trans (hi j).symm)
    exact ex ▸ leftmem j _ (p j).start_mem_support
  have inj' : Function.Injective slot := by
    intro i j hij
    by_contra hne
    exact separate i j hne _ (rightmem i) (hij ▸ rightmem j)
  let order := Equiv.ofBijective idx (Finite.injective_iff_bijective.mp inj)
  let rank := Equiv.ofBijective slot (Finite.injective_iff_bijective.mp inj')
  have start (i : Fin m) : x (order.symm i) = root i :=
    (hi _).trans (congrArg root (order.apply_symm_apply i))
  let arm (i : Fin m) := (p (order.symm i)).copy (start i) rfl
  refine ⟨order.symm.trans rank, fun i => y (order.symm i), arm, ?_, ?_, fun i => he _⟩
  · intro i
    simpa only [arm, Walk.isPath_def, Walk.support_copy] using (hs (order.symm i)).support_nodup
  · intro i j hne z hz hz'
    simp only [arm, Walk.support_copy] at hz hz'
    exact separate _ _ (fun h => hne (order.symm.injective h)) _ (leftmem _ _ hz) (leftmem _ _ hz')

theorem cutPaths_of_shores (root : Fin m ↪ V) (eligible : V → Fin m → Prop)
    (shore : ∀ (S W : Finset V) (j : Fin m), S.card ≤ j.val →
      m ≤ W.card + S.card → Disjoint W S →
      (∀ x ∈ W, ∀ y, G.Adj x y → y ∈ W ∨ y ∈ S) →
      ∃ y ∈ W, eligible y j) :
    CutPaths G (univ.map root) eligible := by
  classical
  intro S j hj
  let W := univ.filter fun y => ∃ (x : V) (p : G.Walk x y),
    x ∈ univ.map root ∧ ∀ z ∈ p.support, z ∉ S
  have mem (y : V) : y ∈ W ↔ ∃ (x : V) (p : G.Walk x y),
      x ∈ univ.map root ∧ ∀ z ∈ p.support, z ∉ S := by simp [W]
  have sub : univ.map root ⊆ W ∪ S := by
    intro x hx
    by_cases hs : x ∈ S
    · exact mem_union_right _ hs
    · exact mem_union_left _ ((mem x).mpr ⟨x, .nil, hx, by simpa using hs⟩)
  have sz : m ≤ W.card + S.card := by
    simpa using (card_le_card sub).trans (card_union_le W S)
  have sep : Disjoint W S := Finset.disjoint_left.mpr fun y hy => by
    obtain ⟨x, p, _, hp⟩ := (mem y).mp hy
    exact hp y p.end_mem_support
  have closed (x : V) (hx : x ∈ W) (y : V) (hxy : G.Adj x y) : y ∈ W ∨ y ∈ S := by
    by_cases hs : y ∈ S
    · exact Or.inr hs
    obtain ⟨v, p, hv, hp⟩ := (mem x).mp hx
    apply Or.inl
    refine (mem y).mpr ⟨v, p.concat hxy, hv, ?_⟩
    intro z hz
    have hz' : z ∈ p.support ∨ z = y := by simpa using hz
    exact hz'.elim (hp z) (fun e => e ▸ hs)
  obtain ⟨y, hy, he⟩ := shore S W j hj sz sep closed
  obtain ⟨x, p, hx, hp⟩ := (mem y).mp hy
  exact ⟨x, y, p, hx, he, hp⟩

theorem degree_on_shore [DecidableRel G.Adj] {W S : Finset V} {x : V}
    (closed : ∀ y, G.Adj x y → y ∈ W ∨ y ∈ S) :
    G.degree x ≤ ((G.neighborFinset x) ∩ W).card + S.card := by
  have sub : G.neighborFinset x ⊆ (G.neighborFinset x ∩ W) ∪ S := by
    intro y hy
    rcases closed y ((G.mem_neighborFinset x y).mp hy) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hy, h⟩)
    · exact mem_union_right _ h
  simpa only [card_neighborFinset_eq_degree] using
    (card_le_card sub).trans (card_union_le _ _)

theorem degeneracy_linkage [DecidableRel G.Adj] (root : Fin m ↪ V) (d : ℕ)
    (peel : ∀ W : Finset V, W.Nonempty → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ d) :
    ∃ (σ : Equiv.Perm (Fin m)) (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      ∀ i, G.degree (tip i) ≤ d + (σ i).val := by
  apply simultaneousPaths root (fun v j => G.degree v ≤ d + j.val)
  apply cutPaths_of_shores
  intro S W j hj size _ closed
  have hW : W.Nonempty := card_pos.mp (by have := j.isLt; omega)
  obtain ⟨x, hx, hdeg⟩ := peel W hW
  exact ⟨x, hx, (degree_on_shore (W := W) (S := S) (closed x hx)).trans (Nat.add_le_add hdeg hj)⟩

theorem core_vertex [DecidableRel G.Adj] (A S W : Finset V) (a : ℕ)
    (hne : W.Nonempty) (hin : W ⊆ A) (hdis : Disjoint W S)
    (closed : ∀ x ∈ W, ∀ y, G.Adj x y → y ∈ W ∨ y ∈ S)
    (exterior : ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ x ∈ W, G.degree x + 1 ≤ a + max A.card S.card := by
  classical
  let Z := S \ A
  let E (x : V) := Z.bipartiteAbove G.Adj x
  obtain ⟨x, hx, hmin⟩ := W.exists_min_image (fun x => (E x).card) hne
  have bound (y : V) (hy : y ∈ Z) : (W.bipartiteBelow G.Adj y).card ≤ a := by
    apply (card_le_card _).trans (exterior y (mem_sdiff.mp hy).2)
    intro z hz
    obtain ⟨hzW, hzy⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hzy.symm, hin hzW⟩
  have counted : W.card * (E x).card ≤ Z.card * a :=
    Finset.card_mul_le_card_mul G.Adj hmin bound
  have near : insert x (G.neighborFinset x) ⊆ W ∪ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact mem_union_left _ hx
    · exact mem_union.mpr (closed x hx y ((G.mem_neighborFinset x y).mp h))
  have next (T : Finset V) (hxT : x ∈ T) (inside : ∀ y ∈ W ∪ S, y ∈ A → y ∈ T) :
      G.degree x + 1 ≤ T.card + (E x).card := by
    have sub : insert x (G.neighborFinset x) ⊆ T ∪ E x := by
      intro y hy
      by_cases hyA : y ∈ A
      · exact mem_union_left _ (inside y (near hy) hyA)
      · have hxy : y ∈ G.neighborFinset x := (mem_insert.mp hy).resolve_left
          (fun h => hyA (h ▸ hin hx))
        have hyS := (mem_union.mp (near hy)).resolve_left (fun h => hyA (hin h))
        exact mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hyS, hyA⟩, (G.mem_neighborFinset x y).mp hxy⟩)
    simpa [G.notMem_neighborFinset_self] using (card_le_card sub).trans (card_union_le _ _)
  have all := card_le_card near
  rw [card_union_of_disjoint hdis] at all
  simp only [card_insert_of_notMem (G.notMem_neighborFinset_self x),
    card_neighborFinset_eq_degree] at all
  have core := next A (hin hx) (fun _ _ h => h)
  have narrow := next (W ∪ (S ∩ A)) (mem_union_left _ hx) (by
    intro y hy hyA
    rcases mem_union.mp hy with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_inter.mpr ⟨h, hyA⟩))
  have narrowSize := card_union_le W (S ∩ A)
  have zsize : Z.card + (S ∩ A).card = S.card := card_sdiff_add_card_inter S A
  refine ⟨x, hx, ?_⟩
  have wpos := card_pos.mpr hne
  rcases le_or_gt W.card a with h | h
  · omega
  rcases le_or_gt Z.card W.card with hz | hz
  · have : (E x).card ≤ a := by
      exact Nat.le_of_mul_le_mul_left (counted.trans (Nat.mul_le_mul_right _ hz)) wpos
    omega
  · by_contra! hbad
    have key : S.card + a < W.card + (S ∩ A).card + (E x).card := by omega
    have grow : W.card * (S.card + a) < W.card * (W.card + (S ∩ A).card + (E x).card) :=
      Nat.mul_lt_mul_of_pos_left key wpos
    have even : 0 ≤ ((W.card : ℤ) - a) * ((Z.card : ℤ) - W.card) :=
      mul_nonneg (by omega) (by omega)
    zify at grow counted zsize
    rw [← zsize] at grow
    nlinarith only [grow, counted, even]

def ceiling (m M a i : ℕ) : ℕ :=
  if i < m - M then a + i else max (a + i) (a + M - 1)

theorem core_linkage [DecidableRel G.Adj] (root : Fin m ↪ V) (A : Finset V) (a : ℕ)
    (peel : ∀ W : Finset V, ¬ W ⊆ A →
      ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a)
    (exterior : ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ (σ : Equiv.Perm (Fin m)) (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      ∀ i, G.degree (tip i) ≤ ceiling m A.card a (σ i).val := by
  apply simultaneousPaths root (fun v j => G.degree v ≤ ceiling m A.card a j.val)
  apply cutPaths_of_shores
  intro S W j hs size dis closed
  by_cases h : W ⊆ A
  · have hW : W.Nonempty := card_pos.mp (by have := j.isLt; omega)
    obtain ⟨x, hx, hdeg⟩ := core_vertex A S W a hW h dis closed exterior
    have wc := card_le_card h
    refine ⟨x, hx, ?_⟩
    rw [ceiling, if_neg (by omega)]
    omega
  · obtain ⟨x, hx, hdeg⟩ := peel W h
    have b := (degree_on_shore (W := W) (S := S) (closed x hx)).trans (Nat.add_le_add hdeg hs)
    refine ⟨x, hx, ?_⟩
    unfold ceiling
    split <;> omega

theorem sum_shift (d a : ℕ) :
    (∑ i ∈ range d, (a+i)) = d*a + ∑ i ∈ range d, i := by
  rw [Finset.sum_add_distrib (f := fun _ : ℕ => a) (g := fun i : ℕ => i)]
  simp

theorem core_sum (m M a : ℕ) (hsize : M + a = m + 1)
    (ha : 2 ≤ a) (hgap : 2*a+1 ≤ m) :
    (∑ i ∈ range m, ceiling m M a i) + m/2 ≤ m*m := by
  let d := a - 1
  let b := M - d
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hb : 3 ≤ b := by dsimp [b, d]; omega
  have hM : M = d + b := by dsimp [b, d]; omega
  have hm : m = (d + b) + d := by dsimp [b, d]; omega
  have ha' : a = d + 1 := by dsimp [d]; omega
  have small (i : ℕ) (hi : i ∈ range d) : ceiling m M a i = a+i := by
    rw [ceiling, if_pos (by have := mem_range.mp hi; omega)]
  have middle (i : ℕ) (hi : i ∈ range b) : ceiling m M a (d+i) = m := by
    have hi' := mem_range.mp hi
    rw [ceiling, if_neg (by omega)]
    omega
  have large (i : ℕ) (_ : i ∈ range d) : ceiling m M a ((d+b)+i) = a+(d+b)+i := by
    rw [ceiling, if_neg (by omega)]
    omega
  have splitSum : (∑ i ∈ range m, ceiling m M a i) =
      ((∑ i ∈ range d, (a+i)) + (∑ _i ∈ range b, m)) +
      (∑ i ∈ range d, (a+(d+b)+i)) := by
    conv_lhs => arg 1; rw [hm]
    rw [sum_range_add, sum_range_add]
    rw [sum_congr rfl small, sum_congr rfl middle, sum_congr rfl large]
  rw [splitSum]
  simp only [sum_shift, sum_const, card_range, nsmul_eq_mul]
  have gauss := Finset.sum_range_id_mul_two d
  have sub : d-1+1=d := by omega
  have half : m/2 ≤ d+(b-2) := by omega
  have saved : (b-2) ≤ d*(b-2) := by simpa using Nat.mul_le_mul_right (b-2) hd
  have hb2 : b-2+2=b := by omega
  rw [ha', hm]
  rw [hm] at half
  zify at gauss sub half saved hb2 ⊢
  rw [show ((d-1 : ℕ) : ℤ) = d - 1 by omega] at gauss
  rw [show ((b-2 : ℕ) : ℤ) = b - 2 by omega] at half saved
  nlinarith only [gauss, half, saved]

theorem empty_sum (m : ℕ) :
    (∑ i ∈ range m, (m/2 + i)) + m/2 ≤ m*m := by
  rw [sum_shift]
  by_cases hm : m=0
  · simp [hm]
  have gauss := Finset.sum_range_id_mul_two m
  have hfloor : m/2*2 ≤ m := by omega
  have hmul := Nat.mul_le_mul_left m hfloor
  have hsub : m-1+1=m := by omega
  zify at gauss hfloor hmul hsub ⊢
  rw [show ((m-1 : ℕ) : ℤ) = m - 1 by omega] at gauss
  nlinarith only [gauss, hfloor, hmul]

theorem sum_ceiling {f : Fin m → ℕ} (σ : Equiv.Perm (Fin m)) (price : ℕ → ℕ)
    (h : ∀ i, f i ≤ price (σ i).val) :
    (∑ i, f i) ≤ ∑ j ∈ range m, price j := by
  calc
    (∑ i, f i) ≤ ∑ i : Fin m, price (σ i).val := sum_le_sum (fun i _ => h i)
    _ = ∑ i : Fin m, price i.val := Equiv.sum_comp σ (fun i : Fin m => price i.val)
    _ = ∑ j ∈ range m, price j := Fin.sum_univ_eq_sum_range _ _

theorem priced_arms [DecidableRel G.Adj] (root : Fin m ↪ V)
    (structureBound :
      (∀ W : Finset V, W.Nonempty → ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ m/2) ∨
      ∃ (A : Finset V) (a : ℕ), A.card + a = m + 1 ∧ 2 ≤ a ∧ 2*a+1 ≤ m ∧
        (∀ W : Finset V, ¬ W ⊆ A →
          ∃ x ∈ W, ((G.neighborFinset x) ∩ W).card ≤ a) ∧
        ∀ y ∉ A, ((G.neighborFinset y) ∩ A).card ≤ a) :
    ∃ (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) + m/2 ≤ m*m := by
  rcases structureBound with empty | ⟨A, a, size, ha, gap, peel, ext⟩
  · obtain ⟨σ, tip, arm, paths, sep, bounds⟩ := degeneracy_linkage root (m/2) empty
    exact ⟨tip, arm, paths, sep, (Nat.add_le_add_right
      (sum_ceiling σ (fun j => m/2+j) bounds) _).trans (empty_sum m)⟩
  · obtain ⟨σ, tip, arm, paths, sep, bounds⟩ := core_linkage root A a peel ext
    exact ⟨tip, arm, paths, sep, (Nat.add_le_add_right
      (sum_ceiling σ (ceiling m A.card a) bounds) _).trans (core_sum m A.card a size ha gap)⟩

section Peeling

variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev inside (x : V) (W : Finset V) := ((G.neighborFinset x) ∩ W).card

theorem inside_mono {W T : Finset V} (h : W ⊆ T) (x : V) :
    inside G x W ≤ inside G x T := card_le_card (inter_subset_inter_left h)

def Dense (d : ℕ) (W : Finset V) : Prop := ∀ x ∈ W, d < inside G x W

noncomputable def kernel (d : ℕ) : Finset V := by
  classical
  exact univ.filter fun x => ∃ W : Finset V, x ∈ W ∧ Dense G d W

theorem mem_kernel {x : V} {d : ℕ} :
    x ∈ kernel G d ↔ ∃ W : Finset V, x ∈ W ∧ Dense G d W := by
  classical
  simp [kernel]

theorem kernel_dense (d : ℕ) : Dense G d (kernel G d) := by
  intro x hx
  obtain ⟨W, hx, hw⟩ := (mem_kernel G).mp hx
  have sub : W ⊆ kernel G d := fun y hy => (mem_kernel G).mpr ⟨W, hy, hw⟩
  exact (hw x hx).trans_le (inside_mono G sub x)

theorem kernel_peel (d : ℕ) (W : Finset V) (hW : ¬ W ⊆ kernel G d) :
    ∃ x ∈ W, x ∉ kernel G d ∧ inside G x W ≤ d := by
  classical
  by_contra! neg
  let A := kernel G d
  have den : Dense G d (W ∪ A) := by
    intro x hx
    by_cases h : x ∈ A
    · exact (kernel_dense G d x h).trans_le (inside_mono G subset_union_right x)
    · have hxW := (mem_union.mp hx).resolve_right h
      exact (neg x hxW h).trans_le (inside_mono G subset_union_left x)
  apply hW
  intro x hx
  exact (mem_kernel G).mpr ⟨W ∪ A, mem_union_left _ hx, den⟩

theorem exterior_degree (d : ℕ) {y : V} (h : y ∉ kernel G d) :
    inside G y (kernel G d) ≤ d := by
  obtain ⟨x, hx, hxa, hdeg⟩ := kernel_peel G d (insert y (kernel G d))
    (fun sub => h (sub (mem_insert_self ..)))
  have e := (mem_insert.mp hx).resolve_right hxa
  subst x
  exact (inside_mono G (subset_insert y _) _).trans hdeg

theorem dense_order (d : ℕ) {A : Finset V} (ha : A.Nonempty) (dense : Dense G d A) :
    d+2 ≤ A.card := by
  obtain ⟨x, hx⟩ := ha
  have sub : G.neighborFinset x ∩ A ⊆ A.erase x := by
    intro y hy
    have he := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun e => (G.notMem_neighborFinset_self x) (e ▸ he.1), he.2⟩
  have h := card_le_card sub
  rw [card_erase_of_mem hx] at h
  have hd := dense x hx
  change d < ((G.neighborFinset x) ∩ A).card at hd
  omega

def SaturatedPaths (m : ℕ) : Prop :=
  ∀ x y : V, x ≠ y → ¬ G.Adj x y →
    ∃ p : G.Walk x y, p.IsPath ∧ m < p.support.length

def EndpointBound (m : ℕ) : Prop :=
  ∀ (x y : V) (p : G.Walk x y), p.IsPath → m < p.support.length →
    inside G x p.support.toFinset + inside G y p.support.toFinset ≤ m

theorem complete_between {m l r : ℕ} (paths : SaturatedPaths G m)
    (endpoint : EndpointBound G m) {A B : Finset V}
    (left : ∀ x ∈ A, l ≤ inside G x A) (right : ∀ y ∈ B, r ≤ inside G y B)
    (big : m < l+r) : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → G.Adj x y := by
  classical
  intro x hx y hy hne
  by_contra missing
  obtain ⟨start, simple, long⟩ := paths x y hne missing
  let possible (n : ℕ) := ∃ (u : V) (_ : u ∈ A) (v : V) (_ : v ∈ B) (p : G.Walk u v),
    p.IsPath ∧ p.support.length = n
  let n := Nat.findGreatest possible (Fintype.card V)
  have witness : possible start.support.length := ⟨x, hx, y, hy, start, simple, rfl⟩
  have large : start.support.length ≤ n :=
    Nat.le_findGreatest simple.support_nodup.length_le_card witness
  obtain ⟨u, hu, v, hv, p, hp, plen⟩ :=
    Nat.findGreatest_spec (P := possible) simple.support_nodup.length_le_card witness
  have maxlen {s t : V} (hs : s ∈ A) (ht : t ∈ B) (q : G.Walk s t) (hq : q.IsPath) :
      q.support.length ≤ n := Nat.le_findGreatest hq.support_nodup.length_le_card
    (show possible q.support.length from ⟨s, hs, t, ht, q, hq, rfl⟩)
  have stopLeft {z : V} (hz : z ∈ A) (hadj : G.Adj u z) : z ∈ p.support := by
    by_contra h
    have b := maxlen hz hv (p.cons hadj.symm) ((Walk.cons_isPath_iff ..).mpr ⟨hp, h⟩)
    simp only [Walk.support_cons, List.length_cons] at b
    omega
  have stopRight {z : V} (hz : z ∈ B) (hadj : G.Adj v z) : z ∈ p.support := by
    by_contra h
    have b := maxlen hu hz (p.concat hadj) ((Walk.concat_isPath_iff ..).mpr ⟨hp, h⟩)
    rw [Walk.support_concat, List.length_append] at b
    simp only [List.length_singleton] at b
    omega
  have leftCount : inside G u A ≤ inside G u p.support.toFinset := by
    apply card_le_card
    intro z hz
    obtain ⟨hadj, hzA⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hadj, List.mem_toFinset.mpr
      (stopLeft hzA ((G.mem_neighborFinset u z).mp hadj))⟩
  have rightCount : inside G v B ≤ inside G v p.support.toFinset := by
    apply card_le_card
    intro z hz
    obtain ⟨hadj, hzB⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hadj, List.mem_toFinset.mpr
      (stopRight hzB ((G.mem_neighborFinset v z).mp hadj))⟩
  have bound := endpoint u v p hp (by omega)
  exact (Nat.not_lt_of_ge ((Nat.add_le_add ((left u hu).trans leftCount)
    ((right v hv).trans rightCount)).trans bound)) big

theorem clique_neighbors {A : Finset V}
    (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) {x : V} (hx : x ∈ A) :
    A.card-1 ≤ inside G x A := by
  rw [← card_erase_of_mem hx]
  apply card_le_card
  intro y hy
  obtain ⟨hne, hya⟩ := mem_erase.mp hy
  exact mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr (cl x hx y hya hne.symm), hya⟩

theorem clique_order_le {A : Finset V} (bound : EndpointBound G m) (hm : 2 ≤ m)
    (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) : A.card ≤ m := by
  classical
  by_contra! large
  have hn : A.toList ≠ [] := by
    intro h
    have eq := congrArg List.length h
    rw [length_toList, List.length_nil] at eq
    omega
  have chain : A.toList.IsChain G.Adj :=
    (A.nodup_toList.isChain).imp_of_mem_imp fun x y hx hy ne =>
      cl x (mem_toList.mp hx) y (mem_toList.mp hy) ne
  let p := Walk.ofSupport A.toList hn chain
  have supp : p.support = A.toList := Walk.support_ofSupport hn chain
  have path : p.IsPath := by rw [Walk.isPath_def, supp]; exact A.nodup_toList
  have hu := mem_toList.mp (supp ▸ p.start_mem_support)
  have hv := mem_toList.mp (supp ▸ p.end_mem_support)
  have b := bound _ _ p path (by simpa only [supp, length_toList] using large)
  rw [supp, toList_toFinset] at b
  have h₁ := clique_neighbors G cl hu
  have h₂ := clique_neighbors G cl hv
  omega

theorem kernel_eq_of_complete {d e : ℕ} (he : e ≤ d)
    {A : Finset V} (hA : A = kernel G d) (size : d < A.card)
    (cross : ∀ x ∈ A, ∀ y ∈ kernel G e, x ≠ y → G.Adj x y) :
    kernel G e = A := by
  classical
  apply Subset.antisymm
  · intro y hy
    by_contra h
    have ex := exterior_degree G d (y := y) (hA ▸ h)
    have sub : A ⊆ G.neighborFinset y ∩ A := by
      intro x hx
      have hxy : x ≠ y := fun h' => h (h' ▸ hx)
      exact mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr (cross x hx y hy hxy).symm, hx⟩
    have b := card_le_card sub
    rw [← hA] at ex
    exact (Nat.not_lt_of_ge (b.trans ex)) size
  · intro x hx
    apply (mem_kernel G).mpr
    refine ⟨A, hx, fun y hy => ?_⟩
    rw [hA] at hy ⊢
    exact he.trans_lt (kernel_dense G d y hy)

theorem peeling_dichotomy (hm : 4 ≤ m) (extra : m < Fintype.card V)
    (mindeg : ∀ x, 2 ≤ G.degree x) (saturated : SaturatedPaths G m)
    (endpoints : EndpointBound G m) :
    (∀ W : Finset V, W.Nonempty → ∃ x ∈ W, inside G x W ≤ m/2) ∨
    ∃ (A : Finset V) (a : ℕ), A.card + a = m + 1 ∧ 2 ≤ a ∧ 2*a+1 ≤ m ∧
      (∀ W : Finset V, ¬ W ⊆ A → ∃ x ∈ W, inside G x W ≤ a) ∧
      ∀ y ∉ A, inside G y A ≤ a := by
  classical
  let A := kernel G (m/2)
  by_cases ha : A.Nonempty
  swap
  · left
    intro W hw
    obtain ⟨x, hx, _, bound⟩ := kernel_peel G (m/2) W (fun sub => ha (hw.mono sub))
    exact ⟨x, hx, bound⟩
  have dense : Dense G (m/2) A := kernel_dense G _
  have low := dense_order G _ ha dense
  have cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y :=
    complete_between G saturated endpoints dense dense (by omega)
  have hi := clique_order_le G endpoints (by omega) cl
  let a := m+1-A.card
  have eqn : A.card + a = m+1 := by dsimp [a]; omega
  have small : a ≤ m/2 := by omega
  have cross : ∀ x ∈ A, ∀ y ∈ kernel G a, x ≠ y → G.Adj x y :=
    complete_between G saturated endpoints (fun _ hx => clique_neighbors G cl hx)
      (kernel_dense G a) (by omega)
  have eqcore : kernel G a = A := kernel_eq_of_complete G small rfl (by omega) cross
  have amin : 2 ≤ a := by
    by_contra! bad
    have allDense : Dense G a univ := by
      intro x _
      simpa [inside] using (show a < G.degree x by have := mindeg x; omega)
    have all : A = univ := eq_univ_of_forall fun x => eqcore ▸
      (mem_kernel G).mpr ⟨univ, mem_univ x, allDense⟩
    rw [all, card_univ] at hi
    omega
  right
  refine ⟨A, a, eqn, amin, by omega, ?_, ?_⟩
  · intro W h
    obtain ⟨x, hx, _, bound⟩ := kernel_peel G a W (eqcore ▸ h)
    exact ⟨x, hx, bound⟩
  · intro y hy
    rw [← eqcore] at hy ⊢
    exact exterior_degree G a hy

end Peeling

def CycleLimit (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ (x : V) (c : G.Walk x x), c.IsCycle → c.length ≤ m

theorem swap_cycle {x y : V} (p : G.Walk x y) (q : G.Walk y x)
    (h : (p.append q).IsCycle) : (q.append p).IsCycle := by
  have hn := h.three_le_length
  rw [Walk.length_append] at hn
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_append, Walk.tail_support_append] at h ⊢
  refine ⟨List.nodup_append_comm.mp h.1, ?_, List.nodup_append_comm.mp h.2.2⟩
  intro e
  have z := congrArg Walk.length e
  simp only [Walk.length_append, Walk.length_nil] at z
  omega

theorem split_edge {x y : V} (w : G.Walk x y) (e : Sym2 V) (h : e ∈ w.edges) :
    ∃ (v z : V) (p : G.Walk x v) (h : G.Adj v z) (q : G.Walk z y),
      s(v,z) = e ∧ w = p.append (q.cons h) := by
  induction w with
  | nil => simp at h
  | @cons x u y g w ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x,u,.nil,g,w,rfl,rfl⟩
    · obtain ⟨v,z,p,f,q,eq,dec⟩ := ih h
      exact ⟨v,z,p.cons g,f,q,eq,congrArg (Walk.cons g) dec⟩

theorem paths_of_maximal (X : SimpleGraph V)
    (hX : Maximal (fun H : SimpleGraph V => CycleLimit H m) X) : SaturatedPaths X m := by
  classical
  intro x y hne missing
  let H := X ⊔ edge x y
  have bad : ¬ CycleLimit H m := hX.not_prop_of_gt (X.lt_sup_edge x y hne missing)
  simp only [CycleLimit, not_forall, not_le] at bad
  obtain ⟨u, c, hc, long⟩ := bad
  have he : s(x,y) ∈ c.edges := by
    by_contra hxy
    have old (e : Sym2 V) (he : e ∈ c.edges) : e ∈ X.edgeSet := by
      have hh := c.edges_subset_edgeSet he
      rw [show H.edgeSet = X.edgeSet ∪ {s(x,y)} by simp only [H, edgeSet_sup, edgeSet_edge_of_ne hne]] at hh
      exact hh.resolve_right (fun eq => hxy (Set.mem_singleton_iff.mp eq ▸ he))
    have limit := hX.prop u (c.transfer X old) (hc.transfer old)
    rw [Walk.length_transfer] at limit
    omega
  obtain ⟨v,z,p,hvz,q,eq,rfl⟩ := split_edge c _ he
  have swapped := swap_cycle p (q.cons hvz) hc
  change (Walk.cons hvz (q.append p)).IsCycle at swapped
  have simple := ((q.append p).cons_isCycle_iff hvz).mp swapped
  have old (e : Sym2 V) (he : e ∈ (q.append p).edges) : e ∈ X.edgeSet := by
    have hh := (q.append p).edges_subset_edgeSet he
    rw [show H.edgeSet = X.edgeSet ∪ {s(x,y)} by simp only [H, edgeSet_sup, edgeSet_edge_of_ne hne]] at hh
    apply hh.resolve_right
    intro h
    have eb : e = s(v,z) := (Set.mem_singleton_iff.mp h).trans eq.symm
    exact simple.2 (eb ▸ he)
  let path := (q.append p).transfer X old
  have valid : path.IsPath := simple.1.transfer old
  have size : m < path.support.length := by
    simp only [Walk.length_append, Walk.length_cons] at long
    simp only [path, Walk.length_support, Walk.length_transfer, Walk.length_append]
    omega
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨path.reverse, valid.reverse, by simpa using size⟩
  · exact ⟨path, valid, size⟩

theorem saturate (G : SimpleGraph V) (limit : CycleLimit G m) :
    ∃ X : SimpleGraph V, G ≤ X ∧ CycleLimit X m ∧ SaturatedPaths X m := by
  classical
  obtain ⟨X, sub, maximal⟩ := Finite.exists_le_maximal (p := fun H => CycleLimit H m) limit
  exact ⟨X, sub, maximal.prop, paths_of_maximal X maximal⟩

theorem degree_floor (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (conn : G.IsKConnected k) (v : V) : k ≤ G.degree v := by
  classical
  by_contra! few
  let S := G.neighborFinset v
  have out : v ∉ S := G.notMem_neighborFinset_self v
  have size : S.card < k := few
  have hconn := conn.2 S size
  have cardlt : (insert v S).card < (univ : Finset V).card := by
    rw [card_insert_of_notMem out, card_univ]
    exact (Nat.succ_le_of_lt size).trans_lt conn.1
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card cardlt
  have yw : w ∉ S := fun h => hw (mem_insert_of_mem h)
  have ne : v ≠ w := fun e => hw (e ▸ mem_insert_self ..)
  obtain ⟨p⟩ := hconn.preconnected ⟨v,out⟩ ⟨w,yw⟩
  have start := p.adj_snd (p.not_nil_of_ne (fun e => ne (congrArg Subtype.val e)))
  exact p.snd.2 ((G.mem_neighborFinset v p.snd.val).mpr start)

theorem conn_mono {G X : SimpleGraph V} (sub : G ≤ X) {k : ℕ}
    (conn : G.IsKConnected k) : X.IsKConnected k := by
  refine ⟨conn.1, fun S h => Connected.mono ?_ (conn.2 S h)⟩
  intro x y
  exact @sub x.val y.val

theorem limit_of_longest (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (h : G.circumference = m) : CycleLimit G m := by
  intro v p hp
  rw [← h, circumference]
  apply le_csSup _ (show p.length ∈ G.cycleLengths from ⟨v, p, hp, rfl⟩)
  refine ⟨G.edgeFinset.card, ?_⟩
  rintro n ⟨z,w,hw,rfl⟩
  exact hw.isTrail.length_le_card_edgeFinset

theorem arms_of_endpoint_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : Fin m ↪ V) (hm : 4 ≤ m) (longest : G.circumference = m)
    (conn : G.IsKConnected 2)
    (endpoint : ∀ (X : SimpleGraph V) [DecidableRel X.Adj], G ≤ X → X.IsKConnected 2 →
      (∀ z (c : X.Walk z z), c.IsCycle → c.length ≤ m) → EndpointBound X m) :
    ∃ (tip : Fin m → V) (arm : ∀ i, G.Walk (root i) (tip i)),
      (∀ i, (arm i).IsPath) ∧
      (∀ i j, i ≠ j → ∀ z ∈ (arm i).support, z ∉ (arm j).support) ∧
      (∑ i, G.degree (tip i)) + m/2 ≤ m*m := by
  classical
  by_cases extra : m < Fintype.card V
  swap
  · refine ⟨root, fun _ => .nil, fun _ => Walk.IsPath.nil, ?_, ?_⟩
    · intro i j h z hz hz'
      simp only [Walk.support_nil, List.mem_singleton] at hz hz'
      exact h (root.injective (hz.symm.trans hz'))
    · have deg (i : Fin m) : G.degree (root i) ≤ m-1 := by
        have := G.degree_lt_card_verts (root i)
        omega
      have sum := Finset.sum_le_sum (s := univ) (fun i _ => deg i)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at sum
      have hm' : m-1+1=m := by omega
      have equal := congrArg (fun i : ℕ => m*i) hm'
      simp only [Nat.mul_add, Nat.mul_one] at equal
      omega
  obtain ⟨X, sub, limit, saturated⟩ := saturate G (limit_of_longest G m longest)
  have cx := conn_mono sub conn
  have covers := peeling_dichotomy X hm extra (degree_floor X cx) saturated (endpoint X sub cx limit)
  have mono (x : V) (W : Finset V) : inside G x W ≤ inside X x W := by
    apply card_le_card
    intro y hy
    obtain ⟨hy, hw⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨(X.mem_neighborFinset x y).mpr (sub ((G.mem_neighborFinset x y).mp hy)), hw⟩
  apply priced_arms
  rcases covers with empty | ⟨A,a,size,ha,gap,peel,ext⟩
  · left
    intro W hw
    obtain ⟨x,hx,h⟩ := empty W hw
    exact ⟨x,hx,(mono ..).trans h⟩
  · right
    refine ⟨A,a,size,ha,gap,?_, fun y hy => (mono ..).trans (ext y hy)⟩
    intro W hw
    obtain ⟨x,hx,h⟩ := peel W hw
    exact ⟨x,hx,(mono ..).trans h⟩

end OMA.CycleLinkage

end
