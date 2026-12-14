import Mathlib

theorem Conjectures.FiveFlow.MobileEquivalence : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Free : E → (E → K) → K → V → V → Prop := fun d f a => Reach (Safe d f a) (Safe d f (-a))
    let Single : E → (E → K) → K → E → V → V → Prop := fun d f a b => Reach (fun e => Safe d f a e ∨ (e=b ∧ b≠d)) (fun e => Safe d f (-a) e ∨ (e=b ∧ b≠d))
    let Flip : E → (E → ℤ) → (E → K) := fun d w e => (w e : K) + if e = d then 1 else 0
    let Lift : E → (E → K) → K → (E → ℤ) → (E → K) := fun d f a w e => f e + a * Flip d w e
    let Mobile : Prop := ∃ d ∈ Long t h, ∃ f, Private d f ∧ ∃ a : K, a ≠ 0 ∧ ∃ b, Single d f a b (h d) (t d)
    let Stuck : Prop := ∀ d ∈ Long t h, ∀ f, Private d f → ∀ a : K, a ≠ 0 → ¬ Free d f a (h d) (t d)
    let ChargeTransfer : E → E → (E → K) → (E → K) → Prop := fun d b f g => ∃ a : K, a ≠ 0 ∧ ∃ w, Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w ∧ Lift d f a w = g ∧ w b ≠ 0
    (Stuck → (Mobile ↔ (∃ d b, d ≠ b ∧ t d ≠ h d ∧ t b ≠ h b ∧ ∃ f g, Private d f ∧ Private b g ∧ ChargeTransfer d b f g ∧ ChargeTransfer b d g f)))) := by
  classical
  intro V E _ _ _ _ t h K ZI BI Long Circ Arc Reach Path Private Safe Free Single Flip Lift
    Mobile Stuck ChargeTransfer
  have reverse (d b : E) (f g : E → K) (hne : d ≠ b)
      (hfg : ChargeTransfer d b f g) : ChargeTransfer b d g f := by
    obtain ⟨a,ha,w,hp,rfl,hw⟩ := hfg
    let δ : E → E → ℤ := fun i e => if e = i then 1 else 0
    let u : E → ℤ := fun e => w b * (w e + δ d e) - δ b e
    have hd : w d = 0 := by
      rcases hp.1 d with hz | hh | hh
      · exact hz
      · exact (hh.2 rfl).elim
      · exact (hh.2 rfl).elim
    have hb : w b = 1 ∨ w b = -1 := by
      rcases hp.1 b with hz | hh | hh
      · exact (hw hz).elim
      · exact .inl hh.1
      · exact .inr hh.1
    have hu : Path (fun e => e ≠ b) (fun e => e ≠ b) (h b) (t b) u := by
      constructor
      · intro e
        by_cases heb : e = b
        · subst e
          left
          rcases hb with h1 | h1 <;> simp [u, δ, hne.symm, h1]
        by_cases hed : e = d
        · subst e
          rcases hb with h1 | h1 <;> simp [u, δ, hd, hne, h1]
        rcases hp.1 e with hz | hp1 | hm1
        · left
          simp [u, δ, hz, heb, hed]
        · rcases hb with h1 | h1 <;> simp [u, δ, hp1.1, heb, hed, h1]
        · rcases hb with h1 | h1 <;> simp [u, δ, hm1.1, heb, hed, h1]
      · intro x
        have single (i : E) : ZI t h (δ i) x =
            (if t i = x then 1 else 0) - (if h i = x then 1 else 0) := by
          unfold ZI
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
          · simp [δ]
          · intro e _ he
            simp [δ, he]
        have lin : ZI t h u x =
            w b * (ZI t h w x + ZI t h (δ d) x) - ZI t h (δ b) x := by
          unfold ZI
          rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e _
          by_cases ht : t e = x <;> by_cases hh : h e = x <;> simp [u, ht, hh]
          ring
        rw [lin, hp.2 x, single d, single b]
        ring
    refine ⟨-a * (w b : K), ?_, u, hu, ?_, ?_⟩
    · rcases hb with hb' | hb' <;> simp [hb', ha]
    · funext e
      have flip : Flip b u e = (w b : K) * Flip d w e := by
        unfold Flip u δ
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, apply_ite Int.cast,
          Int.cast_one, Int.cast_zero, sub_add_cancel]
      change Lift d f a w e + -a * (w b : K) * Flip b u e = f e
      rw [flip]
      unfold Lift
      rcases hb with hb' | hb' <;> rw [hb'] <;> simp only [Int.cast_neg,Int.cast_one] <;> ring
    · simpa [u, hd, δ, hne] using hw

  have push (w : E → ℤ) (d : E) (s : ℤ) (v : V) :
      ZI t h (fun e => w e + if e = d then s else 0) v =
      ZI t h w v + ((if t d = v then s else 0) - (if h d = v then s else 0)) := by
    let F (e : E) (u : ℤ) := (if t e = v then u else 0) - (if h e = v then u else 0)
    calc
      _ = ∑ e, (F e (w e) + if e = d then F e s else 0) := by
        refine Finset.sum_congr rfl ?_
        intro e _
        by_cases he : e = d
        · subst e
          by_cases ht : t d = v <;> by_cases hh : h d = v <;> simp [F, ht, hh]
          ring
        · simp [F, he]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have path (p q : E → Prop) (x y : V) (hr : Reach p q x y) :
      ∃ w, Path p q x y w ∧ ∀ e, w e ≠ 0 → t e ≠ h e := by
    let Good (S : Finset V) := ∀ v ∈ S, ∃ w, Path p q x v w ∧
      ∀ e, w e ≠ 0 → t e ∈ S ∧ h e ∈ S ∧ t e ≠ h e
    have grow (v : V) (hv : Reach p q x v) : ∃ S, Good S ∧ v ∈ S := by
      induction hv with
      | refl =>
        refine ⟨{x}, ?_, Finset.mem_singleton_self _⟩
        intro u hu
        have hux := Finset.mem_singleton.mp hu
        subst u
        refine ⟨fun _ => 0, ⟨fun _ => Or.inl rfl, ?_⟩, ?_⟩
        · intro v
          simp [ZI]
        · simp
      | @tail u v _ huv ih =>
        obtain ⟨S, hg, hu⟩ := ih
        by_cases hv : v ∈ S
        · exact ⟨S, hg, hv⟩
        refine ⟨insert v S, ?_, Finset.mem_insert_self _ _⟩
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · obtain ⟨w, ⟨hw, hc⟩, hs⟩ := hg u hu
          obtain ⟨d, hd⟩ := huv
          have hsp : ∃ s : ℤ, (s = 1 ∧ p d ∧ t d = u ∧ h d = a) ∨
              (s = -1 ∧ q d ∧ h d = u ∧ t d = a) := by
            rcases hd with hd | hd
            · exact ⟨1, Or.inl ⟨rfl, hd⟩⟩
            · exact ⟨-1, Or.inr ⟨rfl, hd⟩⟩
          obtain ⟨s, hs'⟩ := hsp
          have hwd : w d = 0 := by
            by_contra hn
            obtain ⟨hm, hn', _⟩ := hs d hn
            rcases hs' with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
            · exact hv (he ▸ hn')
            · exact hv (he ▸ hm)
          refine ⟨fun e => w e + if e = d then s else 0, ⟨?_, ?_⟩, ?_⟩
          · intro e
            by_cases he : e = d
            · subst e
              simp only [ite_true, hwd, zero_add]
              rcases hs' with ⟨hs1, h1, _, _⟩ | ⟨hs1, h1, _, _⟩
              · exact Or.inr (Or.inl ⟨hs1, h1⟩)
              · exact Or.inr (Or.inr ⟨hs1, h1⟩)
            · simpa [he] using hw e
          · intro j
            rw [push, hc]
            rcases hs' with ⟨rfl, _, h1, h2⟩ | ⟨rfl, _, h1, h2⟩
            · rw [h1, h2]
              ring
            · rw [h1, h2]
              split_ifs <;> ring
          · intro e he
            by_cases he' : e = d
            · subst e
              have hua : u ≠ a := fun eq => hv (eq ▸ hu)
              rcases hs' with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
              · rw [h1, h2]
                exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _, hua⟩
              · rw [h1, h2]
                exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, hua.symm⟩
            · obtain ⟨ht, hh, hne⟩ := hs e (by simpa [he'] using he)
              exact ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_of_mem hh, hne⟩
        · obtain ⟨w, hw, hs⟩ := hg a ha
          refine ⟨w, hw, ?_⟩
          intro e he
          obtain ⟨ht, hh, hne⟩ := hs e he
          exact ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_of_mem hh, hne⟩
    obtain ⟨S, hg, hy⟩ := grow y hr
    obtain ⟨w, hw, hs⟩ := hg y hy
    exact ⟨w, hw, fun e he => (hs e he).2.2⟩
  have cut (r : E → ℤ) (S : Finset V) :
      (∑ v ∈ S, ZI t h r v) = ∑ e, ((if t e ∈ S then r e else 0)
        - (if h e ∈ S then r e else 0)) := by
    unfold ZI
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have cutneg (r : E → ℤ) (p q : E → Prop) (x : V)
      (hp : ∀ e, 0 < r e → p e) (hq : ∀ e, r e < 0 → q e) :
      (∑ v ∈ Finset.univ.filter (Reach p q x), ZI t h r v) ≤ 0 := by
    let S := Finset.univ.filter (Reach p q x)
    rw [cut]
    apply Finset.sum_nonpos
    intro e _
    change (if t e ∈ S then r e else 0) - (if h e ∈ S then r e else 0) ≤ 0
    by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S
    · simp [h1, h2]
    · simp only [h1, h2, ite_true, ite_false, sub_zero]
      by_contra! he
      have ht : Reach p q x (t e) := (Finset.mem_filter.mp h1).2
      exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail ht ⟨e, Or.inl ⟨hp e he, rfl, rfl⟩⟩⟩)
    · simp only [h1, h2, ite_true, ite_false, zero_sub, neg_nonpos]
      by_contra! he
      have hh : Reach p q x (h e) := (Finset.mem_filter.mp h2).2
      exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail hh ⟨e, Or.inr ⟨hq e he, rfl, rfl⟩⟩⟩)
    · simp [h1, h2]
  have read (d : E) (f : E → K) (a : K) (w : E → ℤ) (p q : E → Prop)
      (hw : Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w)
      (hp : ∀ e, Safe d f a e → p e) (hq : ∀ e, Safe d f (-a) e → q e)
      (hz : ∀ e, e ≠ d → Lift d f a w e = 0 → p e ∧ q e) :
      Reach p q (h d) (t d) := by
    have hp' (e : E) (he : 0 < w e) : p e := by
      rcases hw.1 e with h0 | ⟨h1, hn⟩ | ⟨h1, _⟩
      · omega
      · by_cases h2 : f e + a = 0
        · exact (hz e hn (by simp [Lift, Flip, hn, h1, h2])).1
        · exact hp e ⟨hn, h2⟩
      · omega
    have hq' (e : E) (he : w e < 0) : q e := by
      rcases hw.1 e with h0 | ⟨h1, _⟩ | ⟨h1, hn⟩
      · omega
      · omega
      · by_cases h2 : f e + (-a) = 0
        · exact (hz e hn (by simpa [Lift, Flip, hn, h1] using h2)).2
        · exact hq e ⟨hn, h2⟩
    by_contra hbad
    let S := Finset.univ.filter (Reach p q (h d))
    have hS : h d ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have ht : t d ∉ S := fun hh => hbad (Finset.mem_filter.mp hh).2
    have hle : (∑ v ∈ S, ZI t h w v) ≤ 0 := cutneg w p q (h d) hp' hq'
    have he : (∑ v ∈ S, ZI t h w v) = 1 := by
      simp only [hw.2, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left hS,
        ite_eq_right ht, sub_zero]
    omega
  have lifted (d : E) (f : E → K) (a : K) (w : E → ℤ)
      (hf : Circ t h f)
      (hw : Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w) :
      Circ t h (Lift d f a w) := by
    intro v
    let z (e : E) := w e + if e = d then (1 : ℤ) else 0
    have hzi : ZI t h z v = 0 := by
      unfold z
      rw [push, hw.2]
      ring
    have hflip (e : E) : Flip d w e = (z e : K) := by
      simp only [Flip, z, Int.cast_add, apply_ite Int.cast, Int.cast_one, Int.cast_zero]
    calc
      _ = BI t h f v + a * (ZI t h z v : K) := by
        unfold BI ZI
        rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro e _
        by_cases h1 : t e = v <;> by_cases h2 : h e = v <;>
          simp [Lift, hflip, h1, h2]
        ring
      _ = 0 := by rw [hf v, hzi, Int.cast_zero, mul_zero, add_zero]
  intro stuck
  constructor
  · rintro ⟨d, hd, f, hf, a, ha, b, hs⟩
    let p := fun e => Safe d f a e ∨ (e = b ∧ b ≠ d)
    let q := fun e => Safe d f (-a) e ∨ (e = b ∧ b ≠ d)
    obtain ⟨w, ⟨hw, hc⟩, hl⟩ := path p q (h d) (t d) hs
    have hw' : Path (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d) w := by
      refine ⟨?_, hc⟩
      intro e
      rcases hw e with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h0
      · refine Or.inr (Or.inl ⟨h1, ?_⟩)
        rcases h2 with h2 | ⟨rfl, h2⟩
        · exact h2.1
        · exact h2
      · refine Or.inr (Or.inr ⟨h1, ?_⟩)
        rcases h2 with h2 | ⟨rfl, h2⟩
        · exact h2.1
        · exact h2
    let g := Lift d f a w
    have hwd : w d = 0 := by
      rcases hw'.1 d with hh | hh | hh
      · exact hh
      · exact (hh.2 rfl).elim
      · exact (hh.2 rfl).elim
    have hgd : g d = a := by
      have hf0 : f d = 0 := (hf.2 d).mpr rfl
      simp [g, Lift, Flip, hwd, hf0]
    have hzero (e : E) (he : g e = 0) : e = b := by
      have hn : e ≠ d := by
        rintro rfl
        exact ha (hgd.symm.trans he)
      rcases hw e with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hf0 : f e = 0 := by simpa [g, Lift, Flip, hn, h0] using he
        exact (hn ((hf.2 e).mp hf0)).elim
      · rcases h2 with h2 | h2
        · exact (h2.2 (by simpa [g, Lift, Flip, hn, h1] using he)).elim
        · exact h2.1
      · rcases h2 with h2 | h2
        · exact (h2.2 (by simpa [g, Lift, Flip, hn, h1] using he)).elim
        · exact h2.1
    have hgb : g b = 0 := by
      by_contra h
      apply stuck d hd f hf a ha
      refine read d f a w (Safe d f a) (Safe d f (-a)) hw'
        (fun _ h => h) (fun _ h => h) ?_
      intro e _ he
      have hh := hzero e he
      subst e
      exact (h he).elim
    have hne : d ≠ b := by
      rintro rfl
      exact ha (hgd.symm.trans hgb)
    have hwb : w b ≠ 0 := by
      intro h0
      have hh : f b = 0 := by simpa [g, Lift, Flip, hne.symm, h0] using hgb
      exact hne.symm ((hf.2 b).mp hh)
    have hg : Private b g :=
      ⟨lifted d f a w hf.1 hw', fun e => ⟨hzero e, fun hh => hh.symm ▸ hgb⟩⟩
    have hfg : ChargeTransfer d b f g := ⟨a, ha, w, hw', rfl, hwb⟩
    exact ⟨d, b, hne, (Finset.mem_filter.mp hd).2, hl b hwb,
      f, g, hf, hg, hfg, reverse d b f g hne hfg⟩
  · rintro ⟨d, b, hne, hd, _, f, g, hf, hg, ⟨a, ha, w, hw, hfg, _⟩, _⟩
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, f, hf, a, ha, b, ?_⟩
    refine read d f a w (fun e => Safe d f a e ∨ (e = b ∧ b ≠ d))
      (fun e => Safe d f (-a) e ∨ (e = b ∧ b ≠ d)) hw
      (fun _ h => Or.inl h) (fun _ h => Or.inl h) ?_
    intro e _ he
    rw [hfg] at he
    have hb := (hg.2 e).mp he
    exact ⟨Or.inr ⟨hb, hne.symm⟩, Or.inr ⟨hb, hne.symm⟩⟩
