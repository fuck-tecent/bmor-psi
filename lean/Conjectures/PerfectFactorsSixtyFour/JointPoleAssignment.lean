import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

theorem Conjectures.PerfectFactorsSixtyFour.JointPoleAssignment : (by
    classical
    exact ∀ (b : ZMod 59) (E : Bool → ZMod 59 → Bool → ZMod 59)
      (H : Fin 4 → (ZMod 59 ⊕ Fin 5) → (ZMod 59 ⊕ Fin 5))
      (P : Bool × ZMod 59 × Bool → Prop),
      let inv := fun (i : ZMod 59) (x y : Bool) (f : (ZMod 59 ⊕ Fin 5) → Bool) =>
        f (.inl i) = f (.inr 0) ∧
        f (.inl (E false i x)) = f (.inr 1) ∧
        f (.inl (E false i (Bool.not x))) = f (.inr 2) ∧
        f (.inl (E true i y)) = f (.inr 3) ∧
        f (.inl (E true i (Bool.not y))) = f (.inr 4) ∧
        ∀ v : ZMod 59, v ≠ i → (∀ c a, v ≠ E c i a) →
          f (.inl v) = f (.inl (2 * i - v))
      let joined := fun (i : ZMod 59) (x y : Bool) (k : Fin 4) =>
        ∀ f : (ZMod 59 ⊕ Fin 5) → Bool,
          inv i x y f → (∀ v, f (H k v) = f v) → ∀ u v, f u = f v
      let allowed := fun (i : ZMod 59) (x y : Bool) =>
        if i = 0 then x = false ∧ y = false else ∀ k, joined i x y k
      let bar := fun u : Bool × ZMod 59 × Bool => (u.1, u.2.1, Bool.not u.2.2)
      let ban := fun u v : Bool × ZMod 59 × Bool =>
        (∃ i x y, u = (false,i,x) ∧ v = (true,i,y) ∧ ¬ allowed i x y) ∨
        (∃ c i j x y, u = (c,i,x) ∧ v = (c,j,y) ∧ i ≠ j ∧
          (E c i x = E c j y ∨ E c i (Bool.not x) = E c j (Bool.not y)))
      let step := fun u v : Bool × ZMod 59 × Bool => ban u (bar v) ∨ ban (bar v) u
      let reach := Relation.ReflTransGen step
      2 ≤ b.val → b.val ≤ 29 →
      E false 0 false = 1 → E false 0 true = -1 →
      E true 0 false = b → E true 0 true = -b →
      (∀ c i, E c i false + E c i true = 2 * i) →
      (∀ i, Function.Injective (fun a : Bool × Bool => E a.1 i a.2)) →
      (∀ k, Function.Involutive (H k) ∧ ∀ v, H k v ≠ v) →
        ((∃ h : Bool → ZMod 59 → Bool,
          h false 0 = false ∧ h true 0 = false ∧
          (∀ u, P u → h u.1 u.2.1 = u.2.2) ∧
          (∀ c, Function.Bijective (fun i => E c i (h c i)) ∧
            Function.Bijective (fun i => E c i (Bool.not (h c i)))) ∧
          ∀ i, i ≠ 0 → ∀ k, joined i (h false i) (h true i) k) ↔
          ((∀ u, ¬ (reach u (bar u) ∧ reach (bar u) u)) ∧
            ∀ u v, P u → P v → ¬ reach u (bar v)))) := by
  classical
  intro b E H P
  dsimp only
  intro _hb1 _hb2 _hE0f _hE0t _hE1f _hE1t _hsum _hinj _hH
  let inv := fun (i : ZMod 59) (x y : Bool) (f : (ZMod 59 ⊕ Fin 5) → Bool) =>
    f (.inl i) = f (.inr 0) ∧
    f (.inl (E false i x)) = f (.inr 1) ∧
    f (.inl (E false i (Bool.not x))) = f (.inr 2) ∧
    f (.inl (E true i y)) = f (.inr 3) ∧
    f (.inl (E true i (Bool.not y))) = f (.inr 4) ∧
    ∀ v : ZMod 59, v ≠ i → (∀ c a, v ≠ E c i a) →
      f (.inl v) = f (.inl (2 * i - v))
  let joined := fun (i : ZMod 59) (x y : Bool) (k : Fin 4) =>
    ∀ f : (ZMod 59 ⊕ Fin 5) → Bool,
      inv i x y f → (∀ v, f (H k v) = f v) → ∀ u v, f u = f v
  let allowed := fun (i : ZMod 59) (x y : Bool) =>
    if i = 0 then x = false ∧ y = false else ∀ k, joined i x y k
  let bar : Bool × ZMod 59 × Bool → Bool × ZMod 59 × Bool :=
    fun u => (u.1, u.2.1, Bool.not u.2.2)
  let ban : (Bool × ZMod 59 × Bool) → (Bool × ZMod 59 × Bool) → Prop :=
    fun u v =>
      (∃ i x y, u = (false, i, x) ∧ v = (true, i, y) ∧ ¬ allowed i x y) ∨
      (∃ c i j x y, u = (c, i, x) ∧ v = (c, j, y) ∧ i ≠ j ∧
        (E c i x = E c j y ∨ E c i (Bool.not x) = E c j (Bool.not y)))
  let step : (Bool × ZMod 59 × Bool) → (Bool × ZMod 59 × Bool) → Prop :=
    fun u v => ban u (bar v) ∨ ban (bar v) u
  let reach := Relation.ReflTransGen step
  let sat : (Bool → ZMod 59 → Bool) → (Bool × ZMod 59 × Bool) → Prop :=
    fun h u => h u.1 u.2.1 = u.2.2
  have hbar_bar : ∀ u, bar (bar u) = u := by
    rintro ⟨c, i, x⟩
    simp [bar]
  have hsat_bar : ∀ h u, sat h (bar u) ↔ ¬ sat h u := by
    intro h
    rintro ⟨c, i, x⟩
    simp only [sat, bar]
    cases h c i <;> cases x <;> decide
  have hstep_contra : ∀ {u v}, step u v → step (bar v) (bar u) := by
    intro u v huv
    dsimp only [step] at huv ⊢
    rw [hbar_bar u]
    exact huv.symm
  have hreach_contra : ∀ {u v}, reach u v → reach (bar v) (bar u) := by
    intro u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hstep_contra hbc) ih
  have hvalid_iff : ∀ h : Bool → ZMod 59 → Bool,
      (h false 0 = false ∧ h true 0 = false ∧
        (∀ c, Function.Bijective (fun i => E c i (h c i)) ∧
          Function.Bijective (fun i => E c i (Bool.not (h c i)))) ∧
        ∀ i, i ≠ 0 → ∀ k, joined i (h false i) (h true i) k) ↔
      (∀ u v, sat h u → step u v → sat h v) := by
    intro h
    constructor
    · rintro ⟨h0f, h0t, hbij, hj⟩
      have hnot_ban : ∀ u w, sat h u → sat h w → ¬ ban u w := by
        intro u w hu hw hban
        rcases hban with ⟨i, x, y, rfl, rfl, hna⟩ | ⟨c, i, j, x, y, rfl, rfl, hij, hcol⟩
        · dsimp only [sat] at hu hw
          apply hna
          dsimp only [allowed]
          split_ifs with hi0
          · subst hi0
            exact ⟨hu.symm.trans h0f, hw.symm.trans h0t⟩
          · rw [← hu, ← hw]
            exact hj i hi0
        · dsimp only [sat] at hu hw
          rcases hcol with hpos | hneg
          · have hinj_pos := (hbij c).1.injective
            apply hij
            apply hinj_pos
            dsimp only
            rw [hu, hw]
            exact hpos
          · have hinj_neg := (hbij c).2.injective
            apply hij
            apply hinj_neg
            dsimp only
            rw [hu, hw]
            exact hneg
      intro u v hu hstep
      by_contra hnv
      have hbv : sat h (bar v) := (hsat_bar h v).mpr hnv
      rcases hstep with h1 | h2
      · exact hnot_ban u (bar v) hu hbv h1
      · exact hnot_ban (bar v) u hbv hu h2
    · intro hcl
      have hnot_ban : ∀ u w, sat h u → sat h w → ¬ ban u w := by
        intro u w hu hw hban
        have hstep : step u (bar w) := by
          dsimp only [step]
          rw [hbar_bar w]
          exact Or.inl hban
        have hbw : sat h (bar w) := hcl u (bar w) hu hstep
        exact (hsat_bar h w).mp hbw hw
      have hall_allowed : ∀ i, allowed i (h false i) (h true i) := by
        intro i
        by_contra hna
        exact hnot_ban (false, i, h false i) (true, i, h true i) rfl rfl
          (Or.inl ⟨i, h false i, h true i, rfl, rfl, hna⟩)
      have h0 := hall_allowed 0
      dsimp only [allowed] at h0
      simp only [ite_true] at h0
      refine ⟨h0.1, h0.2, ?_, ?_⟩
      · intro c
        constructor
        · rw [← Finite.injective_iff_bijective]
          intro i j heq
          by_contra hij
          exact hnot_ban (c, i, h c i) (c, j, h c j) rfl rfl
            (Or.inr ⟨c, i, j, h c i, h c j, rfl, rfl, hij, Or.inl heq⟩)
        · rw [← Finite.injective_iff_bijective]
          intro i j heq
          by_contra hij
          exact hnot_ban (c, i, h c i) (c, j, h c j) rfl rfl
            (Or.inr ⟨c, i, j, h c i, h c j, rfl, rfl, hij, Or.inr heq⟩)
      · intro i hi0
        have hi := hall_allowed i
        dsimp only [allowed] at hi
        simp only [hi0, ite_false] at hi
        exact hi
  constructor
  · rintro ⟨h, h0f, h0t, hP, hbij, hj⟩
    have hcl : ∀ u v, sat h u → step u v → sat h v :=
      (hvalid_iff h).mp ⟨h0f, h0t, hbij, hj⟩
    have hrcl : ∀ u v, sat h u → reach u v → sat h v := by
      intro u v hu huv
      induction huv with
      | refl => exact hu
      | tail _ hbc ih => exact hcl _ _ ih hbc
    refine ⟨?_, ?_⟩
    · intro u ⟨h1, h2⟩
      by_cases hu : sat h u
      · exact (hsat_bar h u).mp (hrcl u (bar u) hu h1) hu
      · have hbu : sat h (bar u) := (hsat_bar h u).mpr hu
        exact hu (hrcl (bar u) u hbu h2)
    · intro u v hPu hPv hreach
      have hu : sat h u := hP u hPu
      have hv : sat h v := hP v hPv
      have hbv : sat h (bar v) := hrcl u (bar v) hu hreach
      exact (hsat_bar h v).mp hbv hv
  · rintro ⟨hNoLoop, hP⟩
    let Inv : ((Bool × ZMod 59 × Bool) → Prop) → Prop :=
      fun F => ∀ u, F u → ∀ v, F v → ¬ reach u (bar v)
    let ins : (Bool × ZMod 59 × Bool) → ((Bool × ZMod 59 × Bool) → Prop) →
        ((Bool × ZMod 59 × Bool) → Prop) :=
      fun x F y => y = x ∨ F y
    have hstep_ext : ∀ (F : (Bool × ZMod 59 × Bool) → Prop), Inv F →
        ∀ (c : Bool) (i : ZMod 59),
          Inv (ins (c, i, false) F) ∨ Inv (ins (c, i, true) F) := by
      intro F hInv c i
      by_contra hboth
      have hni1 : ¬ Inv (ins (c, i, false) F) := fun h1 => hboth (Or.inl h1)
      have hni2 : ¬ Inv (ins (c, i, true) F) := fun h2 => hboth (Or.inr h2)
      set a : Bool × ZMod 59 × Bool := (c, i, false)
      have hbara : bar a = (c, i, true) := rfl
      have hex_fail : ∀ x, ¬ Inv (ins x F) →
          reach x (bar x) ∨ ∃ w, F w ∧ reach x (bar w) := by
        intro x hni
        have hex : ∃ u, ins x F u ∧ ∃ v, ins x F v ∧ reach u (bar v) := by
          by_contra hnone
          apply hni
          intro u hu v hv hr
          exact hnone ⟨u, hu, v, hv, hr⟩
        rcases hex with ⟨u, hu, v, hv, hr⟩
        rcases hu with rfl | huF <;> rcases hv with rfl | hvF
        · exact Or.inl hr
        · exact Or.inr ⟨v, hvF, hr⟩
        · have hr' := hreach_contra hr
          rw [hbar_bar v] at hr'
          exact Or.inr ⟨u, huF, hr'⟩
        · exact False.elim (hInv u huF v hvF hr)
      have hf1 := hex_fail a hni1
      have hf2 := hex_fail (bar a) (by rw [hbara]; exact hni2)
      rw [hbar_bar a] at hf2
      rcases hf1 with ha1 | ⟨w1, hw1, hraw1⟩
      · rcases hf2 with ha2 | ⟨w2, hw2, hrba_w2⟩
        · exact hNoLoop a ⟨ha1, ha2⟩
        · have hrw2_a : reach w2 a := by
            have := hreach_contra hrba_w2
            rw [hbar_bar a, hbar_bar w2] at this
            exact this
          exact hInv w2 hw2 w2 hw2 ((hrw2_a.trans ha1).trans hrba_w2)
      · rcases hf2 with ha2 | ⟨w2, hw2, hrba_w2⟩
        · have hrw1_ba : reach w1 (bar a) := by
            have := hreach_contra hraw1
            rw [hbar_bar w1] at this
            exact this
          exact hInv w1 hw1 w1 hw1 ((hrw1_ba.trans ha2).trans hraw1)
        · have hrw2_a : reach w2 a := by
            have := hreach_contra hrba_w2
            rw [hbar_bar a, hbar_bar w2] at this
            exact this
          exact hInv w2 hw2 w1 hw1 (hrw2_a.trans hraw1)
    have hex_list : ∀ (L : List (Bool × ZMod 59)) (F : (Bool × ZMod 59 × Bool) → Prop),
        Inv F →
        ∃ F', (∀ u, F u → F' u) ∧ Inv F' ∧
          ∀ p ∈ L, F' (p.1, p.2, false) ∨ F' (p.1, p.2, true) := by
      intro L
      induction L with
      | nil =>
        intro F hInv
        exact ⟨F, fun _ h => h, hInv, by simp⟩
      | cons p tl ih =>
        intro F hInv
        rcases hstep_ext F hInv p.1 p.2 with hInv1 | hInv2
        · rcases ih (ins (p.1, p.2, false) F) hInv1 with ⟨F', hsub, hInv', htl⟩
          refine ⟨F', fun u hu => hsub u (Or.inr hu), hInv', ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqtl
          · exact Or.inl (hsub (q.1, q.2, false) (Or.inl rfl))
          · exact htl q hqtl
        · rcases ih (ins (p.1, p.2, true) F) hInv2 with ⟨F', hsub, hInv', htl⟩
          refine ⟨F', fun u hu => hsub u (Or.inr hu), hInv', ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqtl
          · exact Or.inr (hsub (q.1, q.2, true) (Or.inl rfl))
          · exact htl q hqtl
    let vars : List (Bool × ZMod 59) :=
      (List.finRange 59).flatMap (fun k : Fin 59 => [(false, (k.val : ZMod 59)), (true, (k.val : ZMod 59))])
    have hmem_vars : ∀ (c : Bool) (i : ZMod 59), (c, i) ∈ vars := by
      intro c i
      dsimp only [vars]
      rw [List.mem_flatMap]
      refine ⟨⟨i.val, i.val_lt⟩, List.mem_finRange _, ?_⟩
      have hcast : ((⟨i.val, i.val_lt⟩ : Fin 59).val : ZMod 59) = i := ZMod.natCast_zmod_val i
      cases c <;> simp [hcast]
    have hInvP : Inv P := fun u hu v hv => hP u v hu hv
    rcases hex_list vars P hInvP with ⟨Fmax, hP_sub, hInvMax, hvars⟩
    have hcomplete : ∀ (c : Bool) (i : ZMod 59),
        Fmax (c, i, false) ∨ Fmax (c, i, true) := fun c i =>
      hvars (c, i) (hmem_vars c i)
    have hno_both : ∀ u, ¬ (Fmax u ∧ Fmax (bar u)) := by
      rintro u ⟨hu, hbu⟩
      exact hInvMax u hu (bar u) hbu (by rw [hbar_bar u])
    let h : Bool → ZMod 59 → Bool := fun c i => decide (Fmax (c, i, true))
    have hsat_iff : ∀ u, sat h u ↔ Fmax u := by
      rintro ⟨c, i, x⟩
      cases x
      · simp only [sat, h, decide_eq_false_iff_not]
        constructor
        · intro hnt
          rcases hcomplete c i with hf | ht
          · exact hf
          · exact False.elim (hnt ht)
        · intro hf ht
          exact hno_both (c, i, false) ⟨hf, ht⟩
      · simp only [sat, h, decide_eq_true_eq]
    have hcl : ∀ u v, sat h u → step u v → sat h v := by
      intro u v hu hstep
      rw [hsat_iff] at hu ⊢
      by_contra hnv
      have hbv : Fmax (bar v) := by
        rcases v with ⟨c, i, x⟩
        cases x
        · rcases hcomplete c i with hf | ht
          · exact False.elim (hnv hf)
          · exact ht
        · rcases hcomplete c i with hf | ht
          · exact hf
          · exact False.elim (hnv ht)
      apply hInvMax u hu (bar v) hbv
      rw [hbar_bar v]
      exact Relation.ReflTransGen.single hstep
    rcases (hvalid_iff h).mpr hcl with ⟨h0f, h0t, hbij, hj⟩
    refine ⟨h, h0f, h0t, ?_, hbij, hj⟩
    intro u hPu
    exact (hsat_iff u).mpr (hP_sub u hPu)
