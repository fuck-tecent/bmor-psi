import Conjectures.ListEdgeColouring.MultigraphVandermondeScheimIdentity.Helpers

namespace MultigraphVandermondeScheimAux

open Classical

noncomputable section

variable {V E : Type}

-- ============================================================================
-- Part 6: Scheim coefficient identity
-- ============================================================================

def cfgDeg (ends : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E)
    (Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)) : E →₀ ℕ :=
  ∑ v : {v : V // v ∈ ActV ends S}, monDeg ρ v.val (Φ v)

def cfgSgn (ends : E → Sym2 V) (S : Finset E)
    (Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)) : ℤ :=
  ∏ v : {v : V // v ∈ ActV ends S}, TriSgn (Φ v 0) (Φ v 1) (Φ v 2)

def ValidCfg (ends : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) :
    Finset ({v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)) :=
  Finset.univ.filter (fun Φ => cfgDeg ends S ρ Φ = DegTwo S)

def rIdx {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hRot : Rot ends S ρ) (v : {v : V // v ∈ ActV ends S}) (e : E)
    (he : e ∈ Star ends S v.val) : Fin 3 :=
  (Finset.mem_image.mp (by rw [hRot v.val v.property]; exact he)).choose

lemma rIdx_spec {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hRot : Rot ends S ρ) (v : {v : V // v ∈ ActV ends S}) (e : E)
    (he : e ∈ Star ends S v.val) :
    ρ v.val (rIdx hRot v e he) = e :=
  (Finset.mem_image.mp (by rw [hRot v.val v.property]; exact he)).choose_spec.2

lemma rIdx_rot {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    (v : {v : V // v ∈ ActV ends S}) (i : Fin 3) :
    rIdx hRot v (ρ v.val i) (rot_mem_star hRot v.property i) = i :=
  rot_injective hCub hRot v.property (rIdx_spec hRot v (ρ v.val i) (rot_mem_star hRot v.property i))

def OneFactors (ends : E → Sym2 V) (S : Finset E) : Finset (Finset E) :=
  S.powerset.filter (fun M => ∀ v ∈ ActV ends S, (Star ends M v).card = 1)

def oneOfCfg {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hRot : Rot ends S ρ) (Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)) : Finset E :=
  S.filter (fun e => ∃ v : {v : V // v ∈ ActV ends S}, ∃ hv : e ∈ Star ends S v.val, Φ v (rIdx hRot v e hv) = 1)

def oneOfCol (S : Finset E) (c : E → Fin 3) : Finset E :=
  S.filter (fun e => c e = 1)

def toOut {ends : E → Sym2 V} {S : Finset E} (ρ : V → Fin 3 → E)
    (Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)) : {v : V // v ∈ ActV ends S} → E :=
  fun v => ρ v.val ((Φ v).symm 0)

def toCol2 (R : Finset E) (c : E → Fin 3) : E → Bool :=
  fun e => if e ∈ R then decide (c e = 2) else false

lemma vpoly_coeff_eq_valid_sum {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E} :
    (VPoly ends S ρ).coeff (DegTwo S) = ∑ Φ ∈ ValidCfg ends S ρ, cfgSgn ends S Φ := by
  have hVPolyExp :
      VPoly ends S ρ =
        ∑ Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3),
          MvPolynomial.monomial (cfgDeg ends S ρ Φ) (cfgSgn ends S Φ) := by
    unfold VPoly
    rw [← Finset.prod_coe_sort (ActV ends S)]
    have hEach : ∀ v : {v : V // v ∈ ActV ends S},
        (MvPolynomial.X (ρ v.val 0) - MvPolynomial.X (ρ v.val 1) : MvPolynomial E ℤ) *
        (MvPolynomial.X (ρ v.val 1) - MvPolynomial.X (ρ v.val 2)) *
        (MvPolynomial.X (ρ v.val 2) - MvPolynomial.X (ρ v.val 0)) =
        ∑ π : Equiv.Perm (Fin 3), MvPolynomial.monomial (monDeg ρ v.val π) (TriSgn (π 0) (π 1) (π 2)) :=
      fun v => vandermonde_expand ρ v.val
    rw [Finset.prod_congr rfl (fun v _ => hEach v), Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro Φ _
    simp only [cfgDeg, cfgSgn]
    clear hEach
    induction (Finset.univ : Finset {v : V // v ∈ ActV ends S}) using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, Finset.prod_insert ha,
        MvPolynomial.monomial_mul_monomial]
  rw [hVPolyExp, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, ValidCfg, Finset.sum_filter]

lemma monDeg_eval {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    (v : {v : V // v ∈ ActV ends S}) (π : Equiv.Perm (Fin 3)) (e : E) :
    monDeg ρ v.val π e =
      if h : e ∈ Star ends S v.val then (π (rIdx hRot v e h)).val else 0 := by
  unfold monDeg
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  have hinj := rot_injective hCub hRot v.property
  by_cases he : e ∈ Star ends S v.val
  · simp only [he, ↓reduceDIte]
    set i := rIdx hRot v e he
    have hi : ρ v.val i = e := rIdx_spec hRot v e he
    rcases fin3_eq_0_1_2 i with h0 | h1 | h2
    · rw [h0] at hi ⊢
      have h01 : ρ v.val 1 ≠ e := fun h => by have := hinj (h.trans hi.symm); cases this
      have h02 : ρ v.val 2 ≠ e := fun h => by have := hinj (h.trans hi.symm); cases this
      simp [hi, h01, h02]
    · rw [h1] at hi ⊢
      have h10 : ρ v.val 0 ≠ e := fun h => by have := hinj (h.trans hi.symm); cases this
      have h12 : ρ v.val 2 ≠ e := fun h => by have := hinj (h.trans hi.symm); cases this
      simp [hi, h10, h12]
    · rw [h2] at hi ⊢
      have h20 : ρ v.val 0 ≠ e := fun h => by have := hinj (h.trans hi.symm); cases this
      have h21 : ρ v.val 1 ≠ e := fun h => by have := hinj (h.trans hi.symm); cases this
      simp [hi, h20, h21]
  · simp only [he, ↓reduceDIte]
    have h0 : ρ v.val 0 ≠ e := fun h => he (h ▸ rot_mem_star hRot v.property 0)
    have h1 : ρ v.val 1 ≠ e := fun h => he (h ▸ rot_mem_star hRot v.property 1)
    have h2 : ρ v.val 2 ≠ e := fun h => he (h ▸ rot_mem_star hRot v.property 2)
    simp [h0, h1, h2]

lemma cfgDeg_apply {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    (Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)) (e : E) :
    cfgDeg ends S ρ Φ e =
      if e ∈ S then
        ∑ v ∈ Finset.univ.filter (fun v : {v : V // v ∈ ActV ends S} => v.val ∈ ends e),
          monDeg ρ v.val (Φ v) e
      else 0 := by
  rw [cfgDeg, finsupp_sum_apply]
  by_cases heS : e ∈ S
  · simp only [heS, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : {v : V // v ∈ ActV ends S} => v.val ∈ ends e)]
    have hZero : ∑ v ∈ Finset.univ.filter (fun v : {v : V // v ∈ ActV ends S} => v.val ∉ ends e),
        monDeg ρ v.val (Φ v) e = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have hnot : e ∉ Star ends S v.val := fun h => (Finset.mem_filter.mp hv).2 (mem_star_iff.mp h).2
      rw [monDeg_eval hCub hRot v (Φ v) e]
      simp only [hnot, ↓reduceDIte]
    rw [hZero, add_zero]
  · simp only [heS, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro v _
    have hnot : e ∉ Star ends S v.val := fun h => heS (mem_star_iff.mp h).1
    rw [monDeg_eval hCub hRot v (Φ v) e]
    simp only [hnot, ↓reduceDIte]

lemma degTwo_apply (S : Finset E) (e : E) :
    DegTwo S e = if e ∈ S then 2 else 0 := by
  rw [DegTwo, finsupp_sum_apply]
  have hpt : ∀ x ∈ S, (Finsupp.single x 2) e = if e = x then 2 else 0 := by
    intro x _
    rw [Finsupp.single_apply]
    by_cases h : x = e
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq]

lemma mem_validCfg_iff {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {S : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    (Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)) :
    Φ ∈ ValidCfg ends S ρ ↔
      ∀ e ∈ S, ∀ u w : {v : V // v ∈ ActV ends S}, ends e = s(u.val, w.val) →
        ∀ (hu : e ∈ Star ends S u.val) (hw : e ∈ Star ends S w.val),
          (Φ u (rIdx hRot u e hu)).val + (Φ w (rIdx hRot w e hw)).val = 2 := by
  simp only [ValidCfg, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hEq e heS u w heuw hu hw
    have hAt := congrArg (fun f : E →₀ ℕ => f e) hEq
    rw [cfgDeg_apply hCub hRot Φ e, degTwo_apply S e] at hAt
    simp only [heS, ↓reduceIte] at hAt
    have huw : u ≠ w := by
      intro h; subst h
      exact hLoop e (by rw [heuw]; simp)
    have hFilt : Finset.univ.filter (fun v : {v : V // v ∈ ActV ends S} => v.val ∈ ends e) = {u, w} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, heuw, Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [hFilt, Finset.sum_pair huw, monDeg_eval hCub hRot u (Φ u) e, monDeg_eval hCub hRot w (Φ w) e] at hAt
    simp only [hu, hw, ↓reduceDIte] at hAt
    exact hAt
  · intro hCond
    ext e
    rw [cfgDeg_apply hCub hRot Φ e, degTwo_apply S e]
    by_cases heS : e ∈ S
    · simp only [heS, ↓reduceIte]
      obtain ⟨u0, w0, huw0, heuw⟩ := sym2_not_isDiag_exists_ne (hLoop e)
      have huU : u0 ∈ ActV ends S := mem_actV_iff.mpr ⟨e, heS, by rw [heuw]; exact Sym2.mem_mk_left u0 w0⟩
      have hwU : w0 ∈ ActV ends S := mem_actV_iff.mpr ⟨e, heS, by rw [heuw]; exact Sym2.mem_mk_right u0 w0⟩
      let u : {v : V // v ∈ ActV ends S} := ⟨u0, huU⟩
      let w : {v : V // v ∈ ActV ends S} := ⟨w0, hwU⟩
      have huw : u ≠ w := fun h => huw0 (congrArg Subtype.val h)
      have hu : e ∈ Star ends S u.val :=
        mem_star_iff.mpr ⟨heS, by change u0 ∈ ends e; rw [heuw]; exact Sym2.mem_mk_left u0 w0⟩
      have hw : e ∈ Star ends S w.val :=
        mem_star_iff.mpr ⟨heS, by change w0 ∈ ends e; rw [heuw]; exact Sym2.mem_mk_right u0 w0⟩
      have hFilt : Finset.univ.filter (fun v : {v : V // v ∈ ActV ends S} => v.val ∈ ends e) = {u, w} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, heuw, Sym2.mem_iff]
        constructor
        · rintro (h | h)
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
      rw [hFilt, Finset.sum_pair huw, monDeg_eval hCub hRot u (Φ u) e, monDeg_eval hCub hRot w (Φ w) e]
      simp only [hu, hw, ↓reduceDIte]
      exact hCond e heS u w heuw hu hw
    · simp only [heS, ↓reduceIte]

lemma oneOfCfg_mem_oneFactors {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {S : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    {Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)} (hΦ : Φ ∈ ValidCfg ends S ρ) :
    oneOfCfg hRot Φ ∈ OneFactors ends S := by
  have hV := (mem_validCfg_iff hLoop hCub hRot Φ).mp hΦ
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  intro v hvU
  let v' : {v : V // v ∈ ActV ends S} := ⟨v, hvU⟩
  let i1 := (Φ v').symm 1
  let e1 := ρ v i1
  have he1Star : e1 ∈ Star ends S v := rot_mem_star hRot hvU i1
  have hStarEq : Star ends (oneOfCfg hRot Φ) v = {e1} := by
    ext e
    rw [mem_star_iff, Finset.mem_singleton]
    simp only [oneOfCfg, Finset.mem_filter]
    constructor
    · rintro ⟨⟨heS, u, hu, hΦu⟩, hve⟩
      have hvStar : e ∈ Star ends S v := mem_star_iff.mpr ⟨heS, hve⟩
      have hΦv : Φ v' (rIdx hRot v' e hvStar) = 1 := by
        by_cases huv : u = v'
        · subst huv; exact hΦu
        · have heuv : ends e = s(u.val, v'.val) := by
            obtain ⟨x, _, hux⟩ := sym2_other_endpoint (hLoop e) (mem_star_iff.mp hu).2
            have hvm : v'.val ∈ s(u.val, x) := hux ▸ hve
            rcases Sym2.mem_iff.mp hvm with hv1 | hv2
            · exact absurd (Subtype.ext hv1.symm) huv
            · exact hux.trans (by rw [hv2])
          have hsum := hV e heS u v' heuv hu hvStar
          rw [hΦu] at hsum
          exact Fin.ext (by omega)
      have hidxEq : rIdx hRot v' e hvStar = i1 := by
        apply (Φ v').injective
        rw [hΦv]; simp [i1]
      rw [← rIdx_spec hRot v' e hvStar, hidxEq]
    · rintro rfl
      have hr : rIdx hRot v' e1 he1Star = i1 := rIdx_rot hCub hRot v' i1
      have h1 : Φ v' (rIdx hRot v' e1 he1Star) = 1 := by
        rw [hr]; simp [i1]
      exact ⟨⟨(mem_star_iff.mp he1Star).1, v', he1Star, h1⟩, (mem_star_iff.mp he1Star).2⟩
  rw [hStarEq, Finset.card_singleton]

lemma oneOfCol_mem_oneFactors [Fintype E] {ends : E → Sym2 V}
    {S : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    {c : E → Fin 3} (hc : c ∈ Col3 ends S) :
    oneOfCol S c ∈ OneFactors ends S := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  intro v hvU
  have hinj := col3_comp_rot_injective hCub hRot hc hvU
  have hbij := Finite.injective_iff_bijective.mp hinj
  obtain ⟨i1, hi1⟩ := hbij.2 1
  have hStarEq : Star ends (oneOfCol S c) v = {ρ v i1} := by
    ext e
    rw [mem_star_iff, Finset.mem_singleton]
    simp only [oneOfCol, Finset.mem_filter]
    constructor
    · rintro ⟨⟨heS, hce1⟩, hve⟩
      have heStar : e ∈ Star ends S v := mem_star_iff.mpr ⟨heS, hve⟩
      rw [← hRot v hvU] at heStar
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heStar
      rw [hinj (hce1.trans hi1.symm)]
    · rintro rfl
      have hr := mem_star_iff.mp (rot_mem_star hRot hvU i1)
      exact ⟨⟨hr.1, hi1⟩, hr.2⟩
  rw [hStarEq, Finset.card_singleton]

lemma validCfg_one_iff {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {S M : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    {Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)}
    (hΦV : Φ ∈ ValidCfg ends S ρ) (hΦM : oneOfCfg hRot Φ = M)
    (v : {v : V // v ∈ ActV ends S}) (i : Fin 3) :
    ρ v.val i ∈ M ↔ Φ v i = 1 := by
  have hV := (mem_validCfg_iff hLoop hCub hRot Φ).mp hΦV
  rw [← hΦM]
  simp only [oneOfCfg, Finset.mem_filter]
  have hrS := rot_mem_star hRot v.property i
  constructor
  · rintro ⟨_, u, hu, hΦu⟩
    by_cases huv : u = v
    · subst huv
      rwa [rIdx_rot hCub hRot _ i] at hΦu
    · have heuv : ends (ρ v.val i) = s(u.val, v.val) := by
        obtain ⟨x, _, hux⟩ := sym2_other_endpoint (hLoop (ρ v.val i)) (mem_star_iff.mp hu).2
        have hvm : v.val ∈ s(u.val, x) := hux ▸ (mem_star_iff.mp hrS).2
        rcases Sym2.mem_iff.mp hvm with hv1 | hv2
        · exact absurd (Subtype.ext hv1.symm) huv
        · exact hux.trans (by rw [hv2])
      have hsum := hV (ρ v.val i) (mem_star_iff.mp hrS).1 u v heuv hu hrS
      rw [hΦu, rIdx_rot hCub hRot v i] at hsum
      exact Fin.ext (by omega)
  · intro h1
    exact ⟨(mem_star_iff.mp hrS).1, v, hrS, by rwa [rIdx_rot hCub hRot v i]⟩

lemma validCfg_char_eq {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {S M : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    {Φ : {v : V // v ∈ ActV ends S} → Equiv.Perm (Fin 3)}
    (hΦV : Φ ∈ ValidCfg ends S ρ) (hΦM : oneOfCfg hRot Φ = M)
    (v : {v : V // v ∈ ActV ends S}) (i : Fin 3) :
    Φ v i = if ρ v.val i ∈ M then 1 else if ρ v.val i = toOut ρ Φ v then 0 else 2 := by
  have h1Iff := validCfg_one_iff hLoop hCub hRot hΦV hΦM v i
  have h0Iff : ρ v.val i = toOut ρ Φ v ↔ Φ v i = 0 := by
    simp only [toOut]
    constructor
    · intro h
      have : i = (Φ v).symm 0 := rot_injective hCub hRot v.property h
      rw [this]; simp
    · intro h
      have : i = (Φ v).symm 0 := by apply (Φ v).injective; simp [h]
      rw [this]
  rcases fin3_eq_0_1_2 (Φ v i) with h | h | h
  · have hne1 : ρ v.val i ∉ M := fun hm => by rw [h1Iff.mp hm] at h; cases h
    simp only [hne1, ↓reduceIte]
    simp only [h0Iff.mpr h, ↓reduceIte]
    exact h
  · simp [h, h1Iff.mpr h]
  · have hne1 : ρ v.val i ∉ M := fun hm => by rw [h1Iff.mp hm] at h; cases h
    have hne0 : ρ v.val i ≠ toOut ρ Φ v := fun h0 => by rw [h0Iff.mp h0] at h; cases h
    simp [h, hne1, hne0]

lemma fiber_valid_sum_eq_orientSum [Fintype E] {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {S M : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    (hM : M ∈ OneFactors ends S) :
    (∑ Φ ∈ (ValidCfg ends S ρ).filter (fun Φ => oneOfCfg hRot Φ = M), cfgSgn ends S Φ) =
      OrientSum (vSgn ρ M) ends (ActV ends S) (S \ M) := by
  have hMsub : M ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  have hM1 : ∀ v ∈ ActV ends S, (Star ends M v).card = 1 := (Finset.mem_filter.mp hM).2
  let U := ActV ends S
  let R := S \ M
  have hValidToOut :
      Finset.image (toOut (ends := ends) (S := S) ρ)
        ((ValidCfg ends S ρ).filter (fun Φ => oneOfCfg hRot Φ = M)) = Orient ends U R := by
    ext out
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨Φ, ⟨hΦV, hΦM⟩, rfl⟩
      have hV := (mem_validCfg_iff hLoop hCub hRot Φ).mp hΦV
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro v
        have hr := mem_star_iff.mp (rot_mem_star hRot v.property ((Φ v).symm 0))
        refine mem_star_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hr.1, ?_⟩, hr.2⟩
        intro hInM
        have h1 := (validCfg_one_iff hLoop hCub hRot hΦV hΦM v ((Φ v).symm 0)).mp hInM
        simp at h1
      · intro e heR u w heuw
        have heS : e ∈ S := (Finset.mem_sdiff.mp heR).1
        have heNotM : e ∉ M := (Finset.mem_sdiff.mp heR).2
        have hu : e ∈ Star ends S u.val := mem_star_iff.mpr ⟨heS, by rw [heuw]; simp⟩
        have hw : e ∈ Star ends S w.val := mem_star_iff.mpr ⟨heS, by rw [heuw]; simp⟩
        have hsum := hV e heS u w heuw hu hw
        have huNe1 : Φ u (rIdx hRot u e hu) ≠ 1 := by
          intro h1
          have hmem : ρ u.val (rIdx hRot u e hu) ∈ M :=
            (validCfg_one_iff hLoop hCub hRot hΦV hΦM u (rIdx hRot u e hu)).mpr h1
          rw [rIdx_spec hRot u e hu] at hmem
          exact heNotM hmem
        have hwNe1 : Φ w (rIdx hRot w e hw) ≠ 1 := by
          intro h1
          have hmem : ρ w.val (rIdx hRot w e hw) ∈ M :=
            (validCfg_one_iff hLoop hCub hRot hΦV hΦM w (rIdx hRot w e hw)).mpr h1
          rw [rIdx_spec hRot w e hw] at hmem
          exact heNotM hmem
        have hu0 : toOut ρ Φ u = e ↔ Φ u (rIdx hRot u e hu) = 0 := by
          simp only [toOut]
          constructor
          · intro h
            have hi : (Φ u).symm 0 = rIdx hRot u e hu :=
              rot_injective hCub hRot u.property (h.trans (rIdx_spec hRot u e hu).symm)
            rw [← hi]; simp
          · intro h
            have hi : (Φ u).symm 0 = rIdx hRot u e hu := by apply (Φ u).injective; simp [h]
            rw [hi, rIdx_spec hRot u e hu]
        have hw0 : toOut ρ Φ w = e ↔ Φ w (rIdx hRot w e hw) = 0 := by
          simp only [toOut]
          constructor
          · intro h
            have hi : (Φ w).symm 0 = rIdx hRot w e hw :=
              rot_injective hCub hRot w.property (h.trans (rIdx_spec hRot w e hw).symm)
            rw [← hi]; simp
          · intro h
            have hi : (Φ w).symm 0 = rIdx hRot w e hw := by apply (Φ w).injective; simp [h]
            rw [hi, rIdx_spec hRot w e hw]
        rw [ne_eq, hu0, hw0]
        rcases fin3_eq_0_1_2 (Φ u (rIdx hRot u e hu)) with ha | ha | ha <;>
          rcases fin3_eq_0_1_2 (Φ w (rIdx hRot w e hw)) with hb | hb | hb <;>
          simp_all
    · intro hout
      have hout' := (Finset.mem_filter.mp hout).2
      have hBuild : ∀ v : {v : V // v ∈ U}, ∃ π : Equiv.Perm (Fin 3),
          ∀ i : Fin 3, π i = if ρ v.val i ∈ M then 1 else if ρ v.val i = out v then 0 else 2 := by
        intro v
        let f : Fin 3 → Fin 3 := fun i => if ρ v.val i ∈ M then 1 else if ρ v.val i = out v then 0 else 2
        have hOutR : out v ∈ Star ends R v.val := hout'.1 v
        have hOutNotM : out v ∉ M := (Finset.mem_sdiff.mp (mem_star_iff.mp hOutR).1).2
        have hinj := rot_injective hCub hRot v.property
        have h1M : ((Finset.univ : Finset (Fin 3)).filter (fun i => ρ v.val i ∈ M)).card = 1 := by
          have hImg : ((Finset.univ : Finset (Fin 3)).filter (fun i => ρ v.val i ∈ M)).image (ρ v.val) =
              Star ends M v.val := by
            ext e
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_star_iff]
            constructor
            · rintro ⟨i, hiM, rfl⟩
              exact ⟨hiM, (mem_star_iff.mp (rot_mem_star hRot v.property i)).2⟩
            · rintro ⟨heM, hve⟩
              have heS : e ∈ Star ends S v.val := mem_star_iff.mpr ⟨hMsub heM, hve⟩
              rw [← hRot v.val v.property] at heS
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp heS
              exact ⟨i, heM, rfl⟩
          rw [← Finset.card_image_of_injective _ hinj, hImg, hM1 v.val v.property]
        obtain ⟨im, himEq⟩ := Finset.card_eq_one.mp h1M
        have hOnlyM : ∀ i : Fin 3, ρ v.val i ∈ M ↔ i = im := by
          intro i
          have : i ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => ρ v.val j ∈ M) ↔ i = im := by
            rw [himEq, Finset.mem_singleton]
          simpa using this
        have hOutStar : out v ∈ Star ends S v.val := Finset.filter_subset_filter _ Finset.sdiff_subset hOutR
        rw [← hRot v.val v.property] at hOutStar
        obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hOutStar
        have hi0ne : i0 ≠ im := fun h => hOutNotM (by rw [← hi0, h]; exact (hOnlyM im).mpr rfl)
        have hEqA : f = fun i : Fin 3 => if i = im then 1 else if i = i0 then 0 else 2 := by
          funext i
          simp only [f, hOnlyM i]
          by_cases him' : i = im
          · simp [him']
          · simp only [him', ↓reduceIte]
            have hiff : ρ v.val i = out v ↔ i = i0 :=
              ⟨fun h => hinj (h.trans hi0.symm), fun h => h ▸ hi0⟩
            simp [hiff]
        have hfInj : Function.Injective f := by
          rw [hEqA]
          exact fin3_three_way_inj im i0 hi0ne
        exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfInj), fun _ => rfl⟩
      let Φ : {v : V // v ∈ U} → Equiv.Perm (Fin 3) := fun v => (hBuild v).choose
      have hΦSpec : ∀ v i, Φ v i = if ρ v.val i ∈ M then 1 else if ρ v.val i = out v then 0 else 2 :=
        fun v i => (hBuild v).choose_spec i
      have hΦValid : Φ ∈ ValidCfg ends S ρ := by
        rw [mem_validCfg_iff hLoop hCub hRot]
        intro e heS u w heuw hu hw
        have hΦu := hΦSpec u (rIdx hRot u e hu)
        have hΦw := hΦSpec w (rIdx hRot w e hw)
        rw [rIdx_spec hRot u e hu] at hΦu
        rw [rIdx_spec hRot w e hw] at hΦw
        by_cases heM : e ∈ M
        · simp [hΦu, hΦw, heM]
        · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨heS, heM⟩
          have hxor := hout'.2 e heR u w heuw
          by_cases huo : e = out u
          · have hwo : e ≠ out w := fun h => hxor.mp huo.symm h.symm
            rw [hΦu, hΦw]
            simp only [heM, ↓reduceIte]
            simp only [hwo, ↓reduceIte]
            simp only [huo, ↓reduceIte]
            rfl
          · have hwo : e = out w := by
              by_contra h
              have : out u = e := hxor.mpr (fun h' => h h'.symm)
              exact huo this.symm
            rw [hΦu, hΦw]
            simp only [heM, ↓reduceIte]
            simp only [huo, ↓reduceIte]
            simp only [hwo, ↓reduceIte]
            rfl
      have hΦM : oneOfCfg hRot Φ = M := by
        ext e
        simp only [oneOfCfg, Finset.mem_filter]
        constructor
        · rintro ⟨_, v, hv, h1⟩
          have hs := hΦSpec v (rIdx hRot v e hv)
          rw [rIdx_spec hRot v e hv] at hs
          rw [hs] at h1
          by_contra heM
          simp only [heM, ↓reduceIte] at h1
          split_ifs at h1 <;> cases h1
        · intro heM
          have heS : e ∈ S := hMsub heM
          obtain ⟨u0, w0, _, heuv⟩ := sym2_not_isDiag_exists_ne (hLoop e)
          have huU : u0 ∈ U := mem_actV_iff.mpr ⟨e, heS, by rw [heuv]; exact Sym2.mem_mk_left u0 w0⟩
          have huStar : e ∈ Star ends S u0 :=
            mem_star_iff.mpr ⟨heS, by rw [heuv]; exact Sym2.mem_mk_left u0 w0⟩
          refine ⟨heS, ⟨u0, huU⟩, huStar, ?_⟩
          have hs := hΦSpec ⟨u0, huU⟩ (rIdx hRot ⟨u0, huU⟩ e huStar)
          rw [rIdx_spec hRot ⟨u0, huU⟩ e huStar] at hs
          simp [hs, heM]
      refine ⟨Φ, ⟨hΦValid, hΦM⟩, ?_⟩
      funext v
      have hOutR : out v ∈ Star ends R v.val := hout'.1 v
      have hOutS : out v ∈ Star ends S v.val := Finset.filter_subset_filter _ Finset.sdiff_subset hOutR
      have hOutNotM : out v ∉ M := (Finset.mem_sdiff.mp (mem_star_iff.mp hOutR).1).2
      have h0 : Φ v (rIdx hRot v (out v) hOutS) = 0 := by
        have hs := hΦSpec v (rIdx hRot v (out v) hOutS)
        rw [rIdx_spec hRot v (out v) hOutS] at hs
        simp [hs, hOutNotM]
      have hi : (Φ v).symm 0 = rIdx hRot v (out v) hOutS := by
        apply (Φ v).injective; simp [h0]
      simp only [toOut]
      rw [hi, rIdx_spec hRot v (out v) hOutS]
  have hToOutInj : Set.InjOn (toOut (ends := ends) (S := S) ρ)
      (((ValidCfg ends S ρ).filter (fun Φ => oneOfCfg hRot Φ = M) : Finset _) : Set _) := by
    intro Φ1 h1 Φ2 h2 hEq
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    funext v
    ext i
    rw [validCfg_char_eq hLoop hCub hRot h1'.1 h1'.2 v i,
      validCfg_char_eq hLoop hCub hRot h2'.1 h2'.2 v i, hEq]
  unfold OrientSum
  change (∑ Φ ∈ (ValidCfg ends S ρ).filter (fun Φ => oneOfCfg hRot Φ = M), cfgSgn ends S Φ) =
    ∑ out ∈ Orient ends U R, ∏ v : {v : V // v ∈ U}, vSgn ρ M v.val (out v)
  rw [← hValidToOut, Finset.sum_image hToOutInj]
  apply Finset.sum_congr rfl
  intro Φ hΦ
  have hΦ' := Finset.mem_filter.mp hΦ
  unfold cfgSgn
  apply Finset.prod_congr rfl
  intro v _
  unfold vSgn
  rw [validCfg_char_eq hLoop hCub hRot hΦ'.1 hΦ'.2 v 0,
    validCfg_char_eq hLoop hCub hRot hΦ'.1 hΦ'.2 v 1,
    validCfg_char_eq hLoop hCub hRot hΦ'.1 hΦ'.2 v 2]

lemma fiber_col3_sum_eq_col2Sum [Fintype E] {ends : E → Sym2 V}
    {S M : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ)
    (hM : M ∈ OneFactors ends S) (hTR : TwoReg ends (ActV ends S) (S \ M)) :
    (∑ c ∈ (Col3 ends S).filter (fun c => oneOfCol S c = M), ColSgn ends S ρ c) =
      Col2Sum (vSgn ρ M) ends (ActV ends S) (S \ M) := by
  have hMsub : M ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  have hM1 : ∀ v ∈ ActV ends S, (Star ends M v).card = 1 := (Finset.mem_filter.mp hM).2
  let U := ActV ends S
  let R := S \ M
  have hZeroStar : ∀ c ∈ Col3 ends S, oneOfCol S c = M → ∀ v ∈ U,
      ∃ i0 : Fin 3, c (ρ v i0) = 0 ∧ (Star ends R v).filter (fun e => toCol2 R c e = false) = {ρ v i0} := by
    intro c hc hcM v hvU
    have hinj := col3_comp_rot_injective hCub hRot hc hvU
    have hbij := Finite.injective_iff_bijective.mp hinj
    obtain ⟨i0, hi0⟩ := hbij.2 0
    refine ⟨i0, hi0, ?_⟩
    ext e
    simp only [Finset.mem_filter, mem_star_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨heR, hve⟩, hfalse⟩
      have heS : e ∈ S := (Finset.mem_sdiff.mp heR).1
      have heNotM : e ∉ M := (Finset.mem_sdiff.mp heR).2
      have hne1 : c e ≠ 1 := fun h1 => heNotM (hcM ▸ Finset.mem_filter.mpr ⟨heS, h1⟩)
      simp only [toCol2, heR, ↓reduceIte, decide_eq_false_iff_not] at hfalse
      have hce0 : c e = 0 := by
        rcases fin3_eq_0_1_2 (c e) with h | h | h
        · exact h
        · exact absurd h hne1
        · exact absurd h hfalse
      have heStar : e ∈ Star ends S v := mem_star_iff.mpr ⟨heS, hve⟩
      rw [← hRot v hvU] at heStar
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heStar
      rw [hinj (hce0.trans hi0.symm)]
    · rintro rfl
      have hr := mem_star_iff.mp (rot_mem_star hRot hvU i0)
      have hNotM : ρ v i0 ∉ M := by
        rw [← hcM]
        intro h
        have h1 := (Finset.mem_filter.mp h).2
        dsimp only at hi0
        rw [hi0] at h1; cases h1
      have hInR : ρ v i0 ∈ R := Finset.mem_sdiff.mpr ⟨hr.1, hNotM⟩
      exact ⟨⟨hInR, hr.2⟩, by simp [toCol2, hInR, hi0]⟩
  have hColToCol2 :
      Finset.image (toCol2 R) ((Col3 ends S).filter (fun c => oneOfCol S c = M)) = Col2 ends U R := by
    ext col
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨hc, hcM⟩, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro e he; simp [toCol2, he]
      · intro v hvU
        obtain ⟨i0, _, hFilt⟩ := hZeroStar c hc hcM v hvU
        rw [hFilt, Finset.card_singleton]
    · intro hcol
      have hcol' := (Finset.mem_filter.mp hcol).2
      let c : E → Fin 3 := fun e => if e ∈ M then 1 else if e ∈ R then (if col e then 2 else 0) else 0
      have hcMem : c ∈ Col3 ends S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro e heS
          have heM : e ∉ M := fun h => heS (hMsub h)
          have heR : e ∉ R := fun h => heS (Finset.mem_sdiff.mp h).1
          simp [c, heM, heR]
        · intro e heS f hfS ⟨hef, v, hve, hvf⟩
          have hvU : v ∈ U := mem_actV_iff.mpr ⟨e, heS, hve⟩
          by_cases heM : e ∈ M <;> by_cases hfM : f ∈ M
          · exfalso
            obtain ⟨m, hmEq⟩ := Finset.card_eq_one.mp (hM1 v hvU)
            have hm1 : e ∈ Star ends M v := mem_star_iff.mpr ⟨heM, hve⟩
            have hm2 : f ∈ Star ends M v := mem_star_iff.mpr ⟨hfM, hvf⟩
            rw [hmEq, Finset.mem_singleton] at hm1 hm2
            exact hef (hm1.trans hm2.symm)
          · have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hfS, hfM⟩
            simp only [c, heM, hfM, hfR, ↓reduceIte]
            cases col f <;> decide
          · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨heS, heM⟩
            simp only [c, heM, hfM, heR, ↓reduceIte]
            cases col e <;> decide
          · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨heS, heM⟩
            have hfR : f ∈ R := Finset.mem_sdiff.mpr ⟨hfS, hfM⟩
            simp only [c, heM, hfM, heR, hfR, ↓reduceIte]
            have hst : Star ends R v = {e, f} :=
              star_eq_pair_of_twoReg hTR hvU (mem_star_iff.mpr ⟨heR, hve⟩)
                (mem_star_iff.mpr ⟨hfR, hvf⟩) hef
            have hcard1 := hcol'.2 v hvU
            rw [hst] at hcard1
            cases hce : col e <;> cases hcf : col f
            · exfalso
              have hf0 : ({e, f} : Finset E).filter (fun x => col x = false) = {e, f} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · exact fun h => h.1
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, hce⟩
                  · exact ⟨Or.inr rfl, hcf⟩
              rw [hf0, Finset.card_pair hef] at hcard1; omega
            · decide
            · decide
            · exfalso
              have hf0 : ({e, f} : Finset E).filter (fun x => col x = false) = ∅ := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false]
                rintro ⟨rfl | rfl, hx⟩
                · rw [hce] at hx; cases hx
                · rw [hcf] at hx; cases hx
              rw [hf0, Finset.card_empty] at hcard1; omega
      have hcM : oneOfCol S c = M := by
        ext e
        simp only [oneOfCol, Finset.mem_filter]
        constructor
        · rintro ⟨_, h1⟩
          by_contra heM
          simp only [c, heM, ↓reduceIte] at h1
          split_ifs at h1 <;> cases h1
        · intro heM
          exact ⟨hMsub heM, by simp [c, heM]⟩
      refine ⟨c, ⟨hcMem, hcM⟩, ?_⟩
      funext e
      by_cases heR : e ∈ R
      · have heNotM : e ∉ M := (Finset.mem_sdiff.mp heR).2
        simp only [toCol2, c, heR, heNotM, ↓reduceIte]
        cases col e <;> decide
      · simp [toCol2, heR, hcol'.1 e heR]
  have hToCol2Inj : Set.InjOn (toCol2 R)
      (((Col3 ends S).filter (fun c => oneOfCol S c = M) : Finset _) : Set _) := by
    intro c1 h1 c2 h2 hEq
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    funext e
    by_cases heS : e ∈ S
    · by_cases heM : e ∈ M
      · have he1 : e ∈ oneOfCol S c1 := h1'.2.symm ▸ heM
        have he2 : e ∈ oneOfCol S c2 := h2'.2.symm ▸ heM
        have h1m : c1 e = 1 := (Finset.mem_filter.mp he1).2
        have h2m : c2 e = 1 := (Finset.mem_filter.mp he2).2
        rw [h1m, h2m]
      · have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨heS, heM⟩
        have h1ne : c1 e ≠ 1 := fun h => heM (h1'.2 ▸ Finset.mem_filter.mpr ⟨heS, h⟩)
        have h2ne : c2 e ≠ 1 := fun h => heM (h2'.2 ▸ Finset.mem_filter.mpr ⟨heS, h⟩)
        have hEval := congrFun hEq e
        simp only [toCol2, heR, ↓reduceIte] at hEval
        rcases fin3_eq_0_1_2 (c1 e) with ha | ha | ha <;>
          rcases fin3_eq_0_1_2 (c2 e) with hb | hb | hb <;>
          simp_all
    · rw [(Finset.mem_filter.mp h1'.1).2.1 e heS, (Finset.mem_filter.mp h2'.1).2.1 e heS]
  unfold Col2Sum
  change (∑ c ∈ (Col3 ends S).filter (fun c => oneOfCol S c = M), ColSgn ends S ρ c) =
    ∑ col ∈ Col2 ends U R, ∏ v ∈ U, colVertSgn (vSgn ρ M) ends R col v
  rw [← hColToCol2, Finset.sum_image hToCol2Inj]
  apply Finset.sum_congr rfl
  intro c hc
  have hc' := Finset.mem_filter.mp hc
  unfold ColSgn
  apply Finset.prod_congr rfl
  intro v hvU
  have hinj := col3_comp_rot_injective hCub hRot hc'.1 hvU
  obtain ⟨i0, hi0, hFilt⟩ := hZeroStar c hc'.1 hc'.2 v hvU
  unfold colVertSgn vSgn
  rw [hFilt, Finset.sum_singleton]
  have hEqI : ∀ i : Fin 3,
      c (ρ v i) = if ρ v i ∈ M then 1 else if ρ v i = ρ v i0 then 0 else 2 := by
    intro i
    have hrS := (mem_star_iff.mp (rot_mem_star hRot hvU i)).1
    have h1Iff : ρ v i ∈ M ↔ c (ρ v i) = 1 := by
      rw [← hc'.2]; simp [oneOfCol, hrS]
    have h0Iff : ρ v i = ρ v i0 ↔ c (ρ v i) = 0 :=
      ⟨fun h => by rw [h, hi0], fun h => by rw [hinj (h.trans hi0.symm)]⟩
    rcases fin3_eq_0_1_2 (c (ρ v i)) with h | h | h
    · have hne1 : ρ v i ∉ M := fun hm => by rw [h1Iff.mp hm] at h; cases h
      simp only [hne1, ↓reduceIte]
      simp only [h0Iff.mpr h, ↓reduceIte]
      exact hi0
    · simp [h, h1Iff.mpr h]
    · have hne1 : ρ v i ∉ M := fun hm => by rw [h1Iff.mp hm] at h; cases h
      have hne0 : ρ v i ≠ ρ v i0 := fun h0 => by rw [h0Iff.mp h0] at h; cases h
      simp [h, hne1, hne0]
  rw [hEqI 0, hEqI 1, hEqI 2]

lemma scheim_coeff_identity [Fintype E] {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {S : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ) :
    (VPoly ends S ρ).coeff (DegTwo S) = (-1 : ℤ) ^ ((ActV ends S).card / 2) * SigSum ends S ρ := by
  have hEven := (handshaking hLoop hCub).2
  have hSumLHS : (∑ Φ ∈ ValidCfg ends S ρ, cfgSgn ends S Φ) =
      ∑ M ∈ OneFactors ends S,
        ∑ Φ ∈ (ValidCfg ends S ρ).filter (fun Φ => oneOfCfg hRot Φ = M), cfgSgn ends S Φ := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun Φ hΦ => oneOfCfg_mem_oneFactors hLoop hCub hRot hΦ)]
  have hSumRHS : SigSum ends S ρ =
      ∑ M ∈ OneFactors ends S,
        ∑ c ∈ (Col3 ends S).filter (fun c => oneOfCol S c = M), ColSgn ends S ρ c := by
    unfold SigSum
    rw [← Finset.sum_fiberwise_of_maps_to (fun c hc => oneOfCol_mem_oneFactors hCub hRot hc)]
  rw [vpoly_coeff_eq_valid_sum, hSumLHS, hSumRHS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hM
  have hMsub : M ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  have hM1 : ∀ v ∈ ActV ends S, (Star ends M v).card = 1 := (Finset.mem_filter.mp hM).2
  have hTR : TwoReg ends (ActV ends S) (S \ M) := by
    refine ⟨?_, ?_⟩
    · intro e heR v hve
      exact mem_actV_iff.mpr ⟨e, (Finset.mem_sdiff.mp heR).1, hve⟩
    · intro v hvU
      have hDisj : Disjoint (Star ends M v) (Star ends (S \ M) v) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_sdiff.mp (mem_star_iff.mp he2).1).2 (mem_star_iff.mp he1).1
      have hUn : Star ends M v ∪ Star ends (S \ M) v = Star ends S v := by
        ext e
        simp only [Finset.mem_union, mem_star_iff, Finset.mem_sdiff]
        constructor
        · rintro (⟨heM, hve⟩ | ⟨⟨heS, _⟩, hve⟩)
          · exact ⟨hMsub heM, hve⟩
          · exact ⟨heS, hve⟩
        · rintro ⟨heS, hve⟩
          by_cases heM : e ∈ M
          · exact Or.inl ⟨heM, hve⟩
          · exact Or.inr ⟨⟨heS, heM⟩, hve⟩
      have hSum := Finset.card_union_of_disjoint hDisj
      rw [hUn, hCub.2 v hvU, hM1 v hvU] at hSum
      omega
  have hAnti : ∀ v ∈ ActV ends S, ∀ e1 ∈ Star ends (S \ M) v, ∀ e2 ∈ Star ends (S \ M) v,
      e1 ≠ e2 → vSgn ρ M v e2 = - vSgn ρ M v e1 :=
    fun v hv e1 h1 e2 h2 hne => vSgn_antisymm hCub hRot hMsub hv (hM1 v hv) h1 h2 hne
  rw [fiber_valid_sum_eq_orientSum hLoop hCub hRot hM,
    fiber_col3_sum_eq_col2Sum hCub hRot hM hTR,
    twoReg_orient_eq_col2 hLoop (vSgn ρ M) (ActV ends S).card (ActV ends S) (S \ M) rfl hEven hTR hAnti]

end

end MultigraphVandermondeScheimAux

theorem Conjectures.ListEdgeColouring.MultigraphVandermondeScheimIdentity : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let Cubic : SetE → Prop := fun S => S.Nonempty ∧ ∀ v ∈ ActV S, (Star S v).card = 3
    let TriSgn : Fin 3 → Fin 3 → Fin 3 → ℤ := fun a b d => if a + 1 = b ∧ b + 1 = d then 1 else -1
    let Col3 : SetE → Finset (E → Fin 3) := fun S => Finset.univ.filter (fun c => (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f)
    let Rot : SetE → (V → Fin 3 → E) → Prop := fun S ρ => ∀ v ∈ ActV S, Finset.univ.image (ρ v) = Star S v
    let ColSgn : SetE → (V → Fin 3 → E) → (E → Fin 3) → ℤ := fun S ρ c => ∏ v ∈ ActV S, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
    let SigSum : SetE → (V → Fin 3 → E) → ℤ := fun S ρ => ∑ c ∈ Col3 S, ColSgn S ρ c
    let VPoly : SetE → (V → Fin 3 → E) → MvPolynomial E ℤ := fun S ρ =>
      ∏ v ∈ ActV S,
        (MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1)) *
        (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2)) *
        (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0))
    let DegTwo : SetE → (E →₀ ℕ) := fun S => ∑ e ∈ S, Finsupp.single e 2
    (Loop → ∀ (S : SetE) (ρ : V → Fin 3 → E), Cubic S → Rot S ρ →
      Even (ActV S).card ∧ 2 * S.card = 3 * (ActV S).card ∧
      6 ∣ (Col3 S).card ∧ 6 ∣ (SigSum S ρ).natAbs ∧
      ((SigSum S ρ).natAbs / 6) % 2 = ((Col3 S).card / 6) % 2 ∧
      (∀ ρ', Rot S ρ' → (SigSum S ρ').natAbs = (SigSum S ρ).natAbs) ∧
      (VPoly S ρ).totalDegree ≤ 2 * S.card ∧
      (VPoly S ρ).coeff (DegTwo S) = (-1 : ℤ) ^ ((ActV S).card / 2) * SigSum S ρ)) := by
  classical
  intro V E _ ends
  dsimp only
  intro hLoop S ρ hCub hRot
  have hActVEq : S.biUnion (fun e => (ends e).toFinset) = MultigraphVandermondeScheimAux.ActV ends S := by
    ext v; simp [MultigraphVandermondeScheimAux.ActV, Sym2.mem_toFinset]
  have hStarEq : ∀ v, S.filter (fun e => v ∈ ends e) = MultigraphVandermondeScheimAux.Star ends S v := by
    intro v; ext e; simp [MultigraphVandermondeScheimAux.Star]
  have hCol3Eq : Finset.univ.filter (fun c : E → Fin 3 =>
      (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f) =
      MultigraphVandermondeScheimAux.Col3 ends S := by
    ext c; simp [MultigraphVandermondeScheimAux.Col3, MultigraphVandermondeScheimAux.Adj]
  have hCub' : MultigraphVandermondeScheimAux.Cubic ends S := by
    refine ⟨hCub.1, fun v hv => ?_⟩
    rw [← hStarEq v]
    exact hCub.2 v (hActVEq.symm ▸ hv)
  have hRot' : MultigraphVandermondeScheimAux.Rot ends S ρ := by
    intro v hv
    rw [← hStarEq v]
    exact hRot v (hActVEq.symm ▸ hv)
  have hHS := MultigraphVandermondeScheimAux.handshaking hLoop hCub'
  have hSix := MultigraphVandermondeScheimAux.six_div_and_parity hLoop hCub' hRot'
  have hDeg := MultigraphVandermondeScheimAux.vpoly_totalDegree_le (ρ := ρ) hLoop hCub'
  have hSch := MultigraphVandermondeScheimAux.scheim_coeff_identity hLoop hCub' hRot'
  have hSigEq : ∀ ρ0 : V → Fin 3 → E,
      (∑ c ∈ Finset.univ.filter (fun c : E → Fin 3 =>
          (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f),
        ∏ v ∈ S.biUnion (fun e => (ends e).toFinset),
          if c (ρ0 v 0) + 1 = c (ρ0 v 1) ∧ c (ρ0 v 1) + 1 = c (ρ0 v 2) then (1 : ℤ) else -1) =
      MultigraphVandermondeScheimAux.SigSum ends S ρ0 := by
    intro ρ0
    rw [hCol3Eq, hActVEq]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hActVEq]; exact hHS.2
  · rw [hActVEq]; exact hHS.1
  · rw [hCol3Eq]; exact hSix.1
  · rw [hSigEq ρ]; exact hSix.2.1
  · rw [hSigEq ρ, hCol3Eq]; exact hSix.2.2
  · intro ρ' hR'
    have hR'' : MultigraphVandermondeScheimAux.Rot ends S ρ' := by
      intro v hv
      rw [← hStarEq v]
      exact hR' v (hActVEq.symm ▸ hv)
    rw [hSigEq ρ', hSigEq ρ]
    exact MultigraphVandermondeScheimAux.rot_invariance hCub' hRot' hR''
  · rw [hActVEq]; exact hDeg
  · rw [hSigEq ρ, hActVEq]; exact hSch
