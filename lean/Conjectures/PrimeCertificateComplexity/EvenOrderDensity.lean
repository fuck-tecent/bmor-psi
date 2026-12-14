import Mathlib

private def cubic {F : Type} [Field F] (a : F × F) (x : F) : F :=
  x ^ 3 + a.1 * x + a.2

private def disc {F : Type} [Field F] (a : F × F) : F :=
  4 * a.1 ^ 3 + 27 * a.2 ^ 2

private noncomputable def roots {F : Type} [Field F] [Fintype F] (a : F × F) :
    Finset F := by
  classical
  exact Finset.univ.filter fun x => cubic a x = 0

private theorem mem_roots {F : Type} [Field F] [Fintype F] (a : F × F) (x : F) :
    x ∈ roots a ↔ cubic a x = 0 := by
  classical
  simp [roots]

private theorem cardFilterProd {α β : Type} [Fintype α] [Fintype β] (P : α → β → Prop)
    [DecidableRel P] :
    (Finset.univ.filter (fun xy : α × β => P xy.1 xy.2)).card =
      ∑ x : α, (Finset.univ.filter (P x)).card := by
  classical
  let s := Finset.univ.filter (fun xy : α × β => P xy.1 xy.2)
  rw [show (Finset.univ.filter (fun xy : α × β => P xy.1 xy.2)) = s from rfl,
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun (xy : α × β) (_ : xy ∈ (s : Set (α × β))) => Finset.mem_univ xy.1)]
  refine Finset.sum_congr rfl fun x _ => ?_
  apply Finset.card_bij (fun xy _ => xy.2)
  · intro xy hxy
    have h := Finset.mem_filter.mp hxy
    have hp := (Finset.mem_filter.mp h.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 ▸ hp⟩
  · intro xy hxy uv huv he
    exact Prod.ext ((Finset.mem_filter.mp hxy).2.trans (Finset.mem_filter.mp huv).2.symm) he
  · intro y hy
    exact ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩, rfl⟩

private theorem cardFilterOutside {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) :
    (Finset.univ.filter (fun x => x ∉ s)).card = Fintype.card α - s.card := by
  have h : (Finset.univ.filter (fun x => x ∉ s)) = Finset.univ \ s := by ext x; simp
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]

private def singularPair {F : Type} [Field F] (r : F) : F × F :=
  (-3 * r ^ 2, 2 * r ^ 3)

private theorem singularPair_injective {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) : Function.Injective (singularPair : F → F × F) := by
  intro x y h
  have hxx : x ^ 2 = y ^ 2 :=
    mul_left_cancel₀ (neg_ne_zero.mpr h3) (congrArg Prod.fst h)
  have hxxx : x ^ 3 = y ^ 3 :=
    mul_left_cancel₀ h2 (congrArg Prod.snd h)
  by_cases hx : x = 0
  · have hy : y ^ 2 = 0 := by simpa [hx] using hxx.symm
    have hy0 : y = 0 := by
      by_contra hn
      exact pow_ne_zero 2 hn hy
    rw [hx, hy0]
  · apply mul_right_cancel₀ (pow_ne_zero 2 hx)
    calc
      x * x ^ 2 = x ^ 3 := by ring
      _ = y ^ 3 := hxxx
      _ = y * x ^ 2 := by rw [hxx]; ring

private theorem disc_eq_zero_iff {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (a : F × F) :
    disc a = 0 ↔ ∃ r : F, singularPair r = a := by
  constructor
  · rcases a with ⟨A, B⟩
    intro h
    change 4 * A ^ 3 + 27 * B ^ 2 = 0 at h
    by_cases hA : A = 0
    · have h27 : (27 : F) ≠ 0 := by
        convert pow_ne_zero 3 h3 using 1
        ring
      have hB : B = 0 := by
        simp only [hA, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at h
        by_contra hn
        exact pow_ne_zero 2 hn ((mul_eq_zero.mp h).resolve_left h27)
      exact ⟨0, by simp [singularPair, hA, hB]⟩
    · let r := -(3 * B) / (2 * A)
      have hrA : 3 * r ^ 2 = -A := by
        dsimp only [r]
        field_simp
        linear_combination h
      have hrAB : 2 * A * r = -(3 * B) := by
        dsimp only [r]
        field_simp
      have hB : 2 * r ^ 3 = B := by
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (_ : (3 : F) * (2 * r ^ 3 - B) = 0)).resolve_left h3
        linear_combination (2 * r) * hrA - hrAB
      refine ⟨r, Prod.ext ?_ hB⟩
      change -3 * r ^ 2 = A
      linear_combination -hrA
  · rintro ⟨r, rfl⟩
    simp only [disc, singularPair]
    ring

private theorem pair_of_roots {F : Type} [Field F] {a : F × F} {x y : F}
    (hxy : x ≠ y) (hx : cubic a x = 0) (hy : cubic a y = 0) :
    a = (-(x^2 + x*y + y^2), x*y*(x+y)) := by
  have hA : a.1 = -(x ^ 2 + x * y + y ^ 2) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (_ : (x - y) * (a.1 - -(x^2 + x*y + y^2)) = 0)).resolve_left
      (sub_ne_zero.mpr hxy)
    dsimp only [cubic] at hx hy
    linear_combination hx - hy
  refine Prod.ext hA ?_
  dsimp only [cubic] at hx
  rw [hA] at hx
  linear_combination hx

private theorem pair_disc {F : Type} [Field F] (x y : F) :
    disc (-(x^2 + x*y + y^2), x*y*(x+y)) =
      -((x-y)^2 * (2*x+y)^2 * (x+2*y)^2) := by
  dsimp only [disc]
  ring

private theorem roots_count {F : Type} [Field F] [Fintype F]
    {a : F × F} (ha : disc a ≠ 0) :
    (roots a).card = 0 ∨ (roots a).card = 1 ∨ (roots a).card = 3 := by
  classical
  by_cases hsmall : (roots a).card ≤ 1
  · omega
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (roots a).card)
    have hpair := pair_of_roots hxy ((mem_roots a x).mp hx) ((mem_roots a y).mp hy)
    have hdisc := ha
    rw [hpair, pair_disc] at hdisc
    let z := -x - y
    have hxz : x ≠ z := by
      intro h
      have hz : 2 * x + y = 0 := by dsimp only [z] at h; linear_combination h
      simp [hz] at hdisc
    have hyz : y ≠ z := by
      intro h
      have hz : x + 2 * y = 0 := by dsimp only [z] at h; linear_combination h
      simp [hz] at hdisc
    have he : roots a = {x,y,z} := by
      ext w
      rw [mem_roots, hpair]
      have hfac : cubic (-(x^2+x*y+y^2), x*y*(x+y)) w =
          (w-x)*(w-y)*(w-z) := by dsimp only [cubic, z]; ring
      rw [hfac]
      simp only [mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    have hnot : x ∉ ({y,z} : Finset F) := by simp [hxy, hxz]
    right
    right
    rw [he, Finset.card_insert_of_notMem hnot, Finset.card_pair hyz]

private noncomputable def curves {F : Type} [Field F] [Fintype F] :
    Finset (F × F) := by
  classical
  exact Finset.univ.filter fun a => disc a ≠ 0

private theorem curves_card {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (curves : Finset (F × F)).card = Fintype.card F ^ 2 - Fintype.card F := by
  classical
  have hs : (Finset.univ.filter (fun a : F × F => disc a = 0)) =
      Finset.univ.image singularPair := by
    ext a
    simp only [Finset.mem_filter_univ, Finset.mem_image, Finset.mem_univ, true_and]
    exact disc_eq_zero_iff h2 h3 a
  unfold curves
  rw [show (Finset.univ.filter (fun a : F × F => disc a ≠ 0)) =
    Finset.univ.filter (fun a => a ∉ (Finset.univ.filter (fun b : F × F => disc b = 0))) from
      by ext a; simp,
    cardFilterOutside, hs, Finset.card_image_of_injective _ (singularPair_injective h2 h3),
    Finset.card_univ, Fintype.card_prod, pow_two]

private theorem sumByZero {F : Type} [Field F] [Fintype F]
    (g : F → ℕ) (a b : ℕ) (ha : g 0 = a) (hb : ∀ x, x ≠ 0 → g x = b) :
    (∑ x : F, g x) = (Fintype.card F - 1) * b + a := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), ha]
  have he : ∑ x ∈ Finset.univ.erase (0 : F), g x =
      ∑ x ∈ Finset.univ.erase (0 : F), b := by
    exact Finset.sum_congr rfl fun x hx => hb x (Finset.mem_erase.mp hx).1
  rw [he, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]
  rfl

private theorem rootSum {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∑ a ∈ (curves : Finset (F × F)), (roots a).card) =
      (Fintype.card F - 1) * (Fintype.card F - 2) + (Fintype.card F - 1) := by
  classical
  let L : Finset ((F × F) × F) := Finset.univ.filter fun ax => disc ax.1 ≠ 0 ∧ cubic ax.1 ax.2 = 0
  let R : Finset (F × F) := Finset.univ.filter fun xA =>
    disc (xA.2, -(xA.1 ^ 3 + xA.2 * xA.1)) ≠ 0
  have hL : L.card = ∑ a ∈ (curves : Finset (F × F)), (roots a).card := by
    dsimp only [L]
    rw [cardFilterProd (fun (a : F × F) (x : F) => disc a ≠ 0 ∧ cubic a x = 0),
      curves, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : disc a ≠ 0 <;> simp [ha, roots]
  have hLR : L.card = R.card := by
    apply Finset.card_bij (fun ax _ => (ax.2, ax.1.1))
    · rintro ⟨⟨A,B⟩,x⟩ h
      have hm := (Finset.mem_filter.mp h).2
      change disc (A,B) ≠ 0 ∧ cubic (A,B) x = 0 at hm
      rw [cubic] at hm
      have hB : B = -(x ^ 3 + A * x) := by linear_combination hm.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hB] using hm.1⟩
    · rintro ⟨⟨A,B⟩,x⟩ h1 ⟨⟨A',B'⟩,x'⟩ h2' he
      change (x,A) = (x',A') at he
      have hx : x = x' := congrArg Prod.fst he
      have hA : A = A' := congrArg Prod.snd he
      subst x'
      subst A'
      have hB := (Finset.mem_filter.mp h1).2.2
      have hB' := (Finset.mem_filter.mp h2').2.2
      change x^3 + A*x + B = 0 at hB
      change x^3 + A*x + B' = 0 at hB'
      have hb : B = B' := by linear_combination hB - hB'
      rw [hb]
    · rintro ⟨x,A⟩ ha
      refine ⟨((A, -(x^3+A*x)), x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact ⟨(Finset.mem_filter.mp ha).2, by dsimp only [cubic]; ring⟩
  have hfour : (4 : F) ≠ 0 := by
    convert mul_ne_zero h2 h2 using 1
    ring
  have hR (x : F) : (Finset.univ.filter (fun A : F =>
       disc (A, -(x ^ 3 + A*x)) ≠ 0)).card =
       Fintype.card F - (if x = 0 then 1 else 2) := by
    let u := -3 * x^2
    let v := u / 4
    have hdisc (A : F) : disc (A, -(x ^ 3 + A*x)) = (A - u)^2 * (4*A - u) := by
      dsimp only [disc, u]
      ring
    have hv (A : F) : (4*A - u = 0) ↔ A = v := by
      change 4*A-u = 0 ↔ A = u / 4
      rw [eq_div_iff hfour]
      constructor <;> intro h <;> linear_combination h
    have he : (Finset.univ.filter (fun A : F => disc (A, -(x ^ 3 + A*x)) ≠ 0)) =
        Finset.univ.filter (fun A : F => A ∉ ({u,v} : Finset F)) := by
      ext A
      simp only [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton, hdisc,
        ne_eq, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, hv]
    rw [he, cardFilterOutside]
    by_cases hx : x = 0
    · simp [u, v, hx]
    · have hu : u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 hx)
      have huv : u ≠ v := by
        intro heq
        have h := (eq_div_iff hfour).mp heq
        have hzero : (3 : F) * u = 0 := by linear_combination h
        exact hu ((mul_eq_zero.mp hzero).resolve_left h3)
      rw [Finset.card_pair huv, ite_eq_right hx]
  rw [← hL, hLR]
  dsimp only [R]
  rw [cardFilterProd (fun (x A : F) => disc (A, -(x^3 + A*x)) ≠ 0)]
  exact sumByZero _ _ _ (by simpa using hR (0 : F)) (fun x hx => by simpa [hx] using hR x)

private noncomputable def orderedRoots {F : Type} [Field F] [Fintype F] (a : F × F) :
    Finset (F × F) := by
  classical
  exact Finset.univ.filter fun xy => xy.1 ∈ roots a ∧ xy.2 ∈ roots a ∧ xy.1 ≠ xy.2

private theorem orderedRoots_card {F : Type} [Field F] [Fintype F] (a : F × F) :
    (orderedRoots a).card = (roots a).card * ((roots a).card - 1) := by
  classical
  unfold orderedRoots
  rw [cardFilterProd (fun (x y : F) => x ∈ roots a ∧ y ∈ roots a ∧ x ≠ y)]
  have hf (x : F) :
      (Finset.univ.filter (fun y : F => x ∈ roots a ∧ y ∈ roots a ∧ x ≠ y)).card =
      if x ∈ roots a then (roots a).card - 1 else 0 := by
    by_cases hx : x ∈ roots a
    · have hset : (Finset.univ.filter (fun y : F => x ∈ roots a ∧ y ∈ roots a ∧ x ≠ y)) =
          (roots a).erase x := by
        ext y
        simp only [Finset.mem_filter_univ, Finset.mem_erase, hx, true_and]
        tauto
      rw [hset, ite_eq_left hx, Finset.card_erase_of_mem hx]
    · simp [hx]
  simp only [hf, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem orderedRootSum {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∑ a ∈ (curves : Finset (F × F)), (orderedRoots a).card) =
      (Fintype.card F - 1) * (Fintype.card F - 3) + (Fintype.card F - 1) := by
  classical
  let mkPair := fun (x y : F) => (-(x ^ 2 + x * y + y ^ 2), x * y * (x + y))
  let L : Finset ((F × F) × (F × F)) := Finset.univ.filter fun ax =>
    disc ax.1 ≠ 0 ∧ ax.2 ∈ orderedRoots ax.1
  let R : Finset (F × F) := Finset.univ.filter fun xy =>
    xy.1 ≠ xy.2 ∧ disc (mkPair xy.1 xy.2) ≠ 0
  have hL : L.card = ∑ a ∈ (curves : Finset (F × F)), (orderedRoots a).card := by
    dsimp only [L]
    rw [cardFilterProd (fun (a xy : F × F) => disc a ≠ 0 ∧ xy ∈ orderedRoots a),
      curves, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : disc a ≠ 0 <;> simp [ha]
  have hpair (ax : (F × F) × (F × F)) (hax : ax ∈ L) :
      ax.2.1 ≠ ax.2.2 ∧ ax.1 = mkPair ax.2.1 ax.2.2 := by
    have ha := (Finset.mem_filter.mp hax).2.2
    have hr := (Finset.mem_filter.mp ha).2
    exact ⟨hr.2.2, pair_of_roots hr.2.2 ((mem_roots _ _).mp hr.1) ((mem_roots _ _).mp hr.2.1)⟩
  have hLR : L.card = R.card := by
    apply Finset.card_bij (fun ax _ => ax.2)
    · intro ax hax
      obtain ⟨hne, hcurve⟩ := hpair ax hax
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hne, hcurve ▸ (Finset.mem_filter.mp hax).2.1⟩
    · intro ax ha bx hb hxy
      apply Prod.ext _ hxy
      rw [(hpair ax ha).2, (hpair bx hb).2, hxy]
    · rintro ⟨x,y⟩ hxy
      have hh := (Finset.mem_filter.mp hxy).2
      refine ⟨(mkPair x y, (x,y)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2, ?_⟩, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (mem_roots _ _).mpr ?_, (mem_roots _ _).mpr ?_, hh.1⟩
      · dsimp only [cubic, mkPair]; ring
      · dsimp only [cubic, mkPair]; ring
  have hR (x : F) : (Finset.univ.filter (fun y : F => x ≠ y ∧ disc (mkPair x y) ≠ 0)).card =
      Fintype.card F - (if x = 0 then 1 else 3) := by
    let u := -(2 * x)
    let v := -x / 2
    have hu (y : F) : 2*x + y = 0 ↔ y = u := by
      dsimp only [u]
      constructor <;> intro h <;> linear_combination h
    have hv (y : F) : x + 2*y = 0 ↔ y = v := by
      change _ ↔ y = -x / 2
      rw [eq_div_iff h2]
      constructor <;> intro h <;> linear_combination h
    have he : (Finset.univ.filter (fun y : F => x ≠ y ∧ disc (mkPair x y) ≠ 0)) =
        Finset.univ.filter (fun y : F => y ∉ ({x,u,v} : Finset F)) := by
      ext y
      simp only [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton, mkPair,
        pair_disc, ne_eq, neg_eq_zero, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, hu, hv]
      grind
    rw [he, cardFilterOutside]
    by_cases hx : x = 0
    · simp [u, v, hx]
    · have h3x := mul_ne_zero h3 hx
      have hxu : x ≠ u := by
        intro h
        apply h3x
        dsimp only [u] at h
        linear_combination h
      have hxv : x ≠ v := by
        intro h
        apply h3x
        have hh := (eq_div_iff h2).mp h
        linear_combination hh
      have huv : u ≠ v := by
        intro h
        apply h3x
        have hh := (eq_div_iff h2).mp h
        dsimp only [u] at hh
        linear_combination -hh
      rw [Finset.card_insert_of_notMem (by simp [hxu, hxv]), Finset.card_pair huv, ite_eq_right hx]
  rw [← hL, hLR]
  dsimp only [R]
  rw [cardFilterProd (fun (x y : F) => x ≠ y ∧ disc (mkPair x y) ≠ 0)]
  exact sumByZero _ _ _ (by simpa using hR (0 : F)) (fun x hx => by simpa [hx] using hR x)

private theorem cardEven_iff_rootsOdd {F : Type} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (a : F × F) : (by
  classical
  exact (2 ∣ 1 + (Finset.univ.filter (fun xy : F × F => xy.2 ^ 2 = cubic a xy.1)).card)
    ↔ (roots a).card % 2 = 1) := by
  classical
  let fiber (x : F) := Finset.univ.filter (fun y : F => y ^ 2 = cubic a x)
  let P := Finset.univ.filter (fun xy : F × F => xy.2 ^ 2 = cubic a xy.1)
  change (2 ∣ 1 + P.card) ↔ (roots a).card % 2 = 1
  have hp : P.card = ∑ x : F, (fiber x).card :=
    cardFilterProd (fun x y : F => y^2 = cubic a x)
  have hr : (roots a).card = ∑ x : F, (if cubic a x = 0 then 1 else 0) := by
    rw [← Finset.sum_filter]
    simp [roots]
  have hterm (x : F) : Even ((fiber x).card + if cubic a x = 0 then 1 else 0) := by
    have he : ((fiber x).card : ℤ) = quadraticChar F (cubic a x) + 1 := by
      simpa only [fiber, Set.toFinset_ofPred] using quadraticChar_card_sqrts hchar (cubic a x)
    by_cases hzero : cubic a x = 0
    · have h : (fiber x).card = 1 := by
        rw [hzero, MulChar.map_zero, zero_add] at he
        exact_mod_cast he
      simp [h, hzero]
    · by_cases hsquare : IsSquare (cubic a x)
      · have hχ := (quadraticChar_one_iff_isSquare hzero).mpr hsquare
        have h : (fiber x).card = 2 := by
          rw [hχ] at he
          exact_mod_cast he
        simp [h, hzero]
      · have hχ := quadraticChar_neg_one_iff_not_isSquare.mpr hsquare
        have h : (fiber x).card = 0 := by
          rw [hχ] at he
          omega
        simp [h, hzero]
  have hsum : Even (P.card + (roots a).card) := by
    rw [hp, hr, ← Finset.sum_add_distrib, Finset.even_sum_iff_even_card_odd]
    have hfilter : Finset.univ.filter (fun x : F =>
        Odd ((fiber x).card + if cubic a x = 0 then 1 else 0)) = ∅ := by
      ext x
      simp [Nat.not_odd_iff_even.mpr (hterm x)]
    simp [hfilter]
  rw [Nat.dvd_iff_mod_eq_zero]
  rw [Nat.even_iff] at hsum
  omega

private theorem countingIdentity {F : Type} [Field F] [Fintype F] : (by
  classical
  exact
    3 * ((curves : Finset (F × F)).filter (fun a => (roots a).card % 2 = 1)).card +
      (∑ a ∈ (curves : Finset (F × F)), (orderedRoots a).card) =
      3 * (∑ a ∈ (curves : Finset (F × F)), (roots a).card)) := by
  classical
  let S : Finset (F × F) := curves
  have hterm (a : F × F) (ha : a ∈ S) :
      3 * (if (roots a).card % 2 = 1 then 1 else 0) + (orderedRoots a).card =
      3 * (roots a).card := by
    have ha' : disc a ≠ 0 := (Finset.mem_filter.mp ha).2
    rcases roots_count ha' with h | h | h <;> simp [orderedRoots_card, h]
  have hsum := Finset.sum_congr rfl hterm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_filter] at hsum
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using hsum

theorem Conjectures.PrimeCertificateComplexity.EvenOrderDensity : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)
    let order := fun a : ZMod p × ZMod p =>
      1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a.1 * xy.1 + a.2)).card

    S.card = p^2-p ∧
      3*p*(S.filter (fun a => 2 ∣ order a)).card = (2*p-1)*S.card) := by
  classical
  intro p hp hp_large
  dsimp only
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp_large)
      ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  let S : Finset (ZMod p × ZMod p) := curves
  let E := S.filter (fun a => (roots a).card % 2 = 1)
  have hS_eq : (Finset.univ.filter (fun a : ZMod p × ZMod p =>
      4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)) = S := by
    dsimp only [S, curves, disc]
    congr
  rw [hS_eq]
  have hset : (S.filter (fun a => 2 ∣ 1 + (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 + a.1 * xy.1 + a.2)).card)) = E := by
    ext a
    simp only [Finset.mem_filter, E]
    have h := cardEven_iff_rootsOdd hchar a
    apply and_congr_right
    intro _
    dsimp only [cubic] at h
    convert h using 4
    congr
  rw [hset]
  have hS : S.card = p^2 - p := by simpa only [S, ZMod.card] using curves_card h2 h3
  refine ⟨hS, ?_⟩
  have hroot : (∑ a ∈ S, (roots a).card) = (p-1)*(p-2)+(p-1) := by
    simpa only [S, ZMod.card] using rootSum h2 h3
  have hpairs : (∑ a ∈ S, (orderedRoots a).card) = (p-1)*(p-3)+(p-1) := by
    simpa only [S, ZMod.card] using orderedRootSum h2 h3
  have hsum : 3 * E.card + (∑ a ∈ S, (orderedRoots a).card) =
      3 * (∑ a ∈ S, (roots a).card) := countingIdentity
  rw [hroot, hpairs] at hsum
  have hE : 3 * E.card = (2*p-1)*(p-1) := by
    have hp1 : 1 ≤ p := by omega
    have hp2 : 2 ≤ p := by omega
    have hp3 : 3 ≤ p := by omega
    have h2p : 1 ≤ 2*p := by omega
    zify [hp1, hp2, hp3, h2p] at hsum ⊢
    nlinarith only [hsum]
  have hS' : S.card = p*(p-1) := by rw [hS, Nat.mul_sub_left_distrib, pow_two, Nat.mul_one]
  calc
    3*p*E.card = p*(3*E.card) := by ring
    _ = p*((2*p-1)*(p-1)) := by rw [hE]
    _ = (2*p-1)*S.card := by rw [hS']; ring
