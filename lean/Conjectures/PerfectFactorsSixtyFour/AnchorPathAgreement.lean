import Mathlib

theorem makePath : (by
    classical
    exact ∀ (r d : ℕ) (p : Fin (d + 1) → Fin 32)
      (m : Fin r → (Fin 32 × Bool) → (Fin 32 × Bool)),
      (let a : (Fin 32 × Bool) → (Fin 32 × Bool) := fun x => (x.1, Bool.not x.2)
       let joined := fun (f g : (Fin 32 × Bool) → (Fin 32 × Bool)) =>
         ∀ c : (Fin 32 × Bool) → Bool,
           (∀ x, c (f x) = c x ∧ c (g x) = c x) → ∀ x y, c x = c y
       (d = 2 ∨ d = 3) → Function.Injective p →
       (∀ i x, m i (m i x) = x ∧ m i x ≠ x) →
       (∀ i, joined a (m i)) →
       (∀ i j, i ≠ j → joined (m i) (m j)) →
       (∀ (i : Fin r) (t : Fin d), ∃ b e : Bool,
          m i (p t.castSucc, b) = (p t.succ, e)) →
       ∃ w : Fin r → Fin (d + 1) → Bool,
         (∀ (i : Fin r) (t : Fin d),
           m i (p t.castSucc, w i t.castSucc) = (p t.succ, Bool.not (w i t.succ))))) := by
  classical
  intro r d p m a joined hd hp hm _ _ path
  choose b e hedge using path
  let w := fun (i : Fin r) (t : Fin (d+1)) =>
    if h : t.val < d then b i ⟨t.val, h⟩ else !(e i ⟨d-1, by omega⟩)
  refine ⟨w, ?_⟩
  intro i t
  have hw : w i t.castSucc = b i t := dite_eq_left t.isLt
  rw [hw, hedge]
  congr 1
  by_cases h : t.succ.val < d
  · let s : Fin d := ⟨t.succ.val, h⟩
    have hs : s.castSucc = t.succ := rfl
    have he : w i t.succ = b i s := dite_eq_left h
    have hn : e i t ≠ b i s := by
      intro H
      have hrev := (hm i (p t.castSucc,b i t)).1
      rw [hedge, H, ← hs, hedge] at hrev
      have heq := hp (congrArg Prod.fst hrev)
      have hv := congrArg Fin.val heq
      simp [s] at hv
      omega
    rw [he]
    cases ht : e i t <;> cases hs' : b i s <;> simp_all
  · have he : w i t.succ = !(e i ⟨d-1, by omega⟩) := dite_eq_right h
    have ht : (⟨d-1, by omega⟩ : Fin d) = t := by
      apply Fin.ext
      change d-1 = t.val
      simp only [Fin.val_succ] at h
      omega
    rw [he, ht, Bool.not_not]

namespace Link
abbrev T := Fin 32 × Bool

theorem blocked {d : ℕ} (hd : d = 2 ∨ d = 3) (p : Fin (d+1) → Fin 32)
    (f g : T → T) (a b : Fin (d+1) → Bool)
    (hf : ∀ x, f (f x) = x ∧ f x ≠ x) (hg : ∀ x, g (g x) = x ∧ g x ≠ x)
    (connected : ∀ c : T → Bool, (∀ x, c (f x) = c x ∧ c (g x) = c x) → ∀ x y, c x = c y)
    (pa : ∀ t : Fin d, f (p t.castSucc, a t.castSucc) = (p t.succ, !(a t.succ)))
    (pb : ∀ t : Fin d, g (p t.castSucc, b t.castSucc) = (p t.succ, !(b t.succ)))
    (u v : Fin (d+1)) (hu : a u = b u) (hv : a v = b v) (huv : u < v) : False := by
  classical
  let S := fun x : T => ∃ k : Fin (d+1), x.1 = p k ∧ u ≤ k ∧ k ≤ v ∧
    (k = u → x.2 = a u) ∧ (k = v → x.2 = !(a v))
  have stable (m : T → T) (w : Fin (d+1) → Bool)
      (hinv : ∀ x, m (m x) = x ∧ m x ≠ x)
      (hw : ∀ t : Fin d, m (p t.castSucc, w t.castSucc) = (p t.succ, !(w t.succ)))
      (hlo : a u = w u) (hhi : a v = w v) (x : T) (hx : S x) : S (m x) := by
    rcases x with ⟨z,r⟩
    obtain ⟨k,hz,l,h,h1,h2⟩ := hx
    change z = p k at hz
    subst z
    change k = u → r = a u at h1
    change k = v → r = !(a v) at h2
    by_cases e : r = w k
    · have hn : k ≠ v := by
        rintro rfl
        have bad := h2 rfl
        rw [e, ← hhi] at bad
        cases hval : a k <;> simp [hval] at bad
      let t : Fin d := ⟨k.val,by omega⟩
      have eq : t.castSucc = k := rfl
      have step := hw t
      rw [eq,← e] at step
      rw [step]
      have ht : t.succ.val = k.val + 1 := rfl
      refine ⟨t.succ,rfl,by omega,by omega,fun he => (by omega),?_⟩
      intro he
      change Bool.not (w t.succ) = Bool.not (a v)
      rw [he,hhi]
    · have hn : u ≠ k := by
        rintro rfl
        exact e ((h1 rfl).trans hlo)
      have er : r = !(w k) := by
        cases r <;> cases hval : w k <;> simp_all only [Bool.not_false, Bool.not_true,
          Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false]
      let t : Fin d := ⟨k.val-1,by omega⟩
      have eq : t.succ = k := by ext; simp [t]; omega
      have step := hw t
      rw [eq, ← er] at step
      rw [← step,(hinv _).1]
      have ht : t.castSucc.val = k.val-1 := rfl
      refine ⟨t.castSucc,rfl,by omega,by omega,?_,fun he => (by omega)⟩
      intro he
      change w t.castSucc = a u
      rw [he,hlo]
  have equiv (m : T → T) (inv : ∀ x, m (m x) = x ∧ m x ≠ x)
      (step : ∀ x, S x → S (m x)) (x : T) : decide (S (m x)) = decide (S x) := by
    have e : S (m x) ↔ S x := ⟨fun h => (inv x).1 ▸ step _ h, step x⟩
    simp only [e]
  have out : ∃ j, ∀ k, j ≠ p k := by
    by_contra! h
    have sur : Function.Surjective p := fun j => by
      obtain ⟨k,hk⟩ := h j
      exact ⟨k,hk.symm⟩
    have bad := Fintype.card_le_of_surjective _ sur
    simp only [Fintype.card_fin] at bad
    omega
  obtain ⟨z,hz⟩ := out
  have c := connected (fun x => decide (S x))
    (fun x => ⟨equiv f hf (stable f a hf pa rfl rfl) x, equiv g hg (stable g b hg pb hu hv) x⟩)
    (p u,a u) (z,false)
  have small : S (p u,a u) := ⟨u,rfl,le_rfl,huv.le,fun _ => rfl,fun h => (huv.ne h).elim⟩
  obtain ⟨k,hk,_⟩ := of_decide_eq_true (c.symm.trans (decide_eq_true small))
  exact hz k hk

end Link

private theorem bitsTriple : ∀ a b c : Bool, (a = b ∨ a = c) ∨ b = c := by decide

private theorem bitsBalance : ∀ a b c d : Bool,
    ¬(a = b ∧ a = c) → ¬(a = b ∧ a = d) → ¬(a = c ∧ a = d) → ¬(b = c ∧ b = d) →
    (a = b ↔ c = d) ∧ ∀ e : Bool,
      (if a = e then 1 else 0) + (if b = e then 1 else 0) +
      (if c = e then 1 else 0) + (if d = e then 1 else 0) = (2 : ℕ) := by decide

private theorem bitsCover {r m : ℕ} (w : Fin r → Fin m → Bool)
    (h : ∀ i j, i ≠ j → ∀ u v, w i u = w j u → w i v = w j v → u = v)
    (i j k : Fin r) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    m ≤ 3 ∧ (m = 3 → ∃! t, w i t = w j t) := by
  let A (x y : Fin r) := Finset.univ.filter (fun t => w x t = w y t)
  have le (x y : Fin r) (hne : x ≠ y) : (A x y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact h x y hne a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have cover : A i j ∪ A i k ∪ A j k = Finset.univ := by
    ext t
    simpa only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true] using bitsTriple (w i t) (w j t) (w k t)
  have hm := Finset.card_union_le (A i j ∪ A i k) (A j k)
  rw [cover, Finset.card_univ, Fintype.card_fin] at hm
  have hh := Finset.card_union_le (A i j) (A i k)
  have h1 := le i j ij
  have h2 := le i k ik
  have h3 := le j k jk
  refine ⟨by omega, fun he => ?_⟩
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < (A i j).card by omega)
  have ht' := (Finset.mem_filter.mp ht).2
  exact ⟨t, ht', fun u hu => h i j ij u t hu ht'⟩

theorem bitsEnd (r d : ℕ) (w : Fin r → Fin (d+1) → Bool)
    (h : ∀ i j, i ≠ j → ∀ u v, w i u = w j u → w i v = w j v → u = v) :
    (d = 3 → r ≤ 2) ∧
    (d = 2 → r = 4 →
      (∀ i j, i ≠ j → ∃! t, w i t = w j t) ∧
      (∀ (t : Fin (d + 1)) (b : Bool),
        (Finset.univ.filter (fun i : Fin r => w i t = b)).card = 2) ∧
      (∀ q : Fin 4 → Fin r, Function.Injective q → ∀ t,
        (w (q 0) t = w (q 1) t ↔ w (q 2) t = w (q 3) t))) := by
  constructor
  · rintro rfl
    by_contra! hr
    have bad := (bitsCover w h ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by simp) (by simp) (by simp)).1
    omega
  rintro rfl rfl
  have noThree (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (t : Fin 3) :
      ¬(w i t = w j t ∧ w i t = w k t) := by
    rintro ⟨hij, hik⟩
    obtain ⟨u, hu⟩ := (show ∀ t : Fin 3, ∃ u, t ≠ u by decide) t
    rcases bitsTriple (w i u) (w j u) (w k u) with (a|a)|a
    · exact hu (h i j ij t u hij a)
    · exact hu (h i k ik t u hik a)
    · exact hu (h j k jk t u (hij.symm.trans hik) a)
  constructor
  · intro i j hij
    obtain ⟨k, hik, hjk⟩ := (show ∀ i j : Fin 4, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
    exact (bitsCover w h i j k hij hik hjk).2 rfl
  constructor
  · intro t b
    rw [Finset.card_filter, Fin.sum_univ_four]
    exact (bitsBalance _ _ _ _
      (noThree 0 1 2 (by decide) (by decide) (by decide) t)
      (noThree 0 1 3 (by decide) (by decide) (by decide) t)
      (noThree 0 2 3 (by decide) (by decide) (by decide) t)
      (noThree 1 2 3 (by decide) (by decide) (by decide) t)).2 b
  · intro q hq t
    exact (bitsBalance _ _ _ _
      (noThree (q 0) (q 1) (q 2) (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) t)
      (noThree (q 0) (q 1) (q 3) (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) t)
      (noThree (q 0) (q 2) (q 3) (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) t)
      (noThree (q 1) (q 2) (q 3) (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) t)).1



theorem Conjectures.PerfectFactorsSixtyFour.AnchorPathAgreement : (by
    classical
    exact ∀ (r d : ℕ) (p : Fin (d + 1) → Fin 32)
      (m : Fin r → (Fin 32 × Bool) → (Fin 32 × Bool)),
      (let a : (Fin 32 × Bool) → (Fin 32 × Bool) := fun x => (x.1, Bool.not x.2)
       let joined := fun (f g : (Fin 32 × Bool) → (Fin 32 × Bool)) =>
         ∀ c : (Fin 32 × Bool) → Bool,
           (∀ x, c (f x) = c x ∧ c (g x) = c x) → ∀ x y, c x = c y
       (d = 2 ∨ d = 3) → Function.Injective p →
       (∀ i x, m i (m i x) = x ∧ m i x ≠ x) →
       (∀ i, joined a (m i)) →
       (∀ i j, i ≠ j → joined (m i) (m j)) →
       (∀ (i : Fin r) (t : Fin d), ∃ b e : Bool,
          m i (p t.castSucc, b) = (p t.succ, e)) →
       ∃ w : Fin r → Fin (d + 1) → Bool,
         (∀ (i : Fin r) (t : Fin d),
           m i (p t.castSucc, w i t.castSucc) = (p t.succ, Bool.not (w i t.succ))) ∧
         (∀ i j, i ≠ j → ∀ u v, w i u = w j u → w i v = w j v → u = v) ∧
         (d = 3 → r ≤ 2) ∧
         (d = 2 → r = 4 →
           (∀ i j, i ≠ j → ∃! t, w i t = w j t) ∧
           (∀ (t : Fin (d + 1)) (b : Bool),
             (Finset.univ.filter (fun i : Fin r => w i t = b)).card = 2) ∧
           (∀ q : Fin 4 → Fin r, Function.Injective q → ∀ t,
             (w (q 0) t = w (q 1) t ↔ w (q 2) t = w (q 3) t))))) := by
  classical
  intro r d p m a joined hd hp hm ha hj e
  obtain ⟨w,hw⟩ := makePath r d p m hd hp hm ha hj e
  have agree (i j : Fin r) (ij : i ≠ j) (u v : Fin (d+1))
      (hu : w i u = w j u) (hv : w i v = w j v) : u = v := by
    rcases lt_trichotomy u v with l|l|l
    · exact (Link.blocked hd p (m i) (m j) (w i) (w j) (hm i) (hm j)
        (hj i j ij) (hw i) (hw j) u v hu hv l).elim
    · exact l
    · exact (Link.blocked hd p (m i) (m j) (w i) (w j) (hm i) (hm j)
        (hj i j ij) (hw i) (hw j) v u hv hu l).elim
  exact ⟨w,hw,agree,bitsEnd r d w agree⟩
