import Mathlib

namespace JaegerBalancedValuationProof

open scoped Classical

section Helpers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V)

private def biZ (f : E → ℤ) (x : V) : ℤ :=
  ∑ e : E, ((if t e = x then f e else (0 : ℤ)) - (if h e = x then f e else (0 : ℤ)))

private def outDeg (v : V) : ℕ :=
  ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card

private def inDeg (v : V) : ℕ :=
  ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card

private def cutSet (S : Finset V) : Finset E :=
  (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))

private def outSet (S : Finset V) : Finset E :=
  (Finset.univ : Finset E).filter (fun e : E => t e ∈ S ∧ h e ∉ S)

private def inSet (S : Finset V) : Finset E :=
  (Finset.univ : Finset E).filter (fun e : E => t e ∉ S ∧ h e ∈ S)

private lemma sum_biZ_eq (f : E → ℤ) (X : Finset V) :
    ∑ v ∈ X, biZ t h f v =
      ∑ e : E, ((if t e ∈ X then f e else (0 : ℤ)) - (if h e ∈ X then f e else (0 : ℤ))) := by
  unfold biZ
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib]
  simp

private lemma sum_biZ_univ (f : E → ℤ) :
    ∑ v : V, biZ t h f v = 0 := by
  rw [sum_biZ_eq]
  simp

private lemma sum_biZ_eq_out_sub_in (f : E → ℤ) (X : Finset V) :
    ∑ v ∈ X, biZ t h f v = (∑ e ∈ outSet t h X, f e) - (∑ e ∈ inSet t h X, f e) := by
  rw [sum_biZ_eq]
  have h1 : ∑ e ∈ outSet t h X, f e =
      ∑ e : E, if t e ∈ X ∧ h e ∉ X then f e else (0 : ℤ) := by
    rw [outSet, Finset.sum_filter]
  have h2 : ∑ e ∈ inSet t h X, f e =
      ∑ e : E, if t e ∉ X ∧ h e ∈ X then f e else (0 : ℤ) := by
    rw [inSet, Finset.sum_filter]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : t e ∈ X <;> by_cases hh : h e ∈ X <;> simp [ht, hh]

private lemma cutSet_card_eq (X : Finset V) :
    (cutSet t h X).card = (outSet t h X).card + (inSet t h X).card := by
  have hdisj : Disjoint (outSet t h X) (inSet t h X) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [outSet, inSet, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
    exact he2.1 he1.1
  have hunion : cutSet t h X = outSet t h X ∪ inSet t h X := by
    ext e
    simp only [cutSet, outSet, inSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma sum_outDeg_sub_inDeg (X : Finset V) :
    ∑ v ∈ X, ((outDeg t v : ℤ) - (inDeg h v : ℤ)) =
      ((outSet t h X).card : ℤ) - ((inSet t h X).card : ℤ) := by
  have h1 : ∀ v : V, ((outDeg t v : ℤ) - (inDeg h v : ℤ)) = biZ t h (fun _ => 1) v := by
    intro v
    unfold outDeg inDeg biZ
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_boole]
  calc
    ∑ v ∈ X, ((outDeg t v : ℤ) - (inDeg h v : ℤ))
        = ∑ v ∈ X, biZ t h (fun _ => 1) v := by
          apply Finset.sum_congr rfl; intro v _; exact h1 v
    _ = (∑ e ∈ outSet t h X, (1 : ℤ)) - (∑ e ∈ inSet t h X, (1 : ℤ)) :=
          sum_biZ_eq_out_sub_in t h (fun _ => 1) X
    _ = ((outSet t h X).card : ℤ) - ((inSet t h X).card : ℤ) := by simp

private lemma biZ_cast_zmod5 (f : E → ℤ) (v : V) :
    ((biZ t h f v : ℤ) : ZMod 5) =
      ∑ e : E, ((if t e = v then (f e : ZMod 5) else (0 : ZMod 5)) -
        (if h e = v then (f e : ZMod 5) else (0 : ZMod 5))) := by
  unfold biZ
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh]

private def oddLift (k : ZMod 5) : ℤ :=
  match k.val with
  | 1 => 1
  | 2 => -3
  | 3 => 3
  | 4 => -1
  | _ => 0

private lemma oddLift_cast (k : ZMod 5) (hk : k ≠ 0) : (oddLift k : ZMod 5) = k := by
  fin_cases k
  · contradiction
  · rfl
  · rfl
  · rfl
  · rfl

private lemma oddLift_abs_le (k : ZMod 5) : |oddLift k| ≤ 3 := by
  fin_cases k <;> decide

private lemma oddLift_mod_two (k : ZMod 5) (hk : k ≠ 0) : oddLift k % 2 = 1 := by
  fin_cases k
  · contradiction
  · decide
  · decide
  · decide
  · decide

private lemma forward_dir
    (hcubic : ∀ v : V, outDeg t v + inDeg h v = 3)
    (hfull : ∃ f : E → ZMod 5,
      (∀ v : V, ∑ e : E, ((if t e = v then f e else (0 : ZMod 5)) -
        (if h e = v then f e else (0 : ZMod 5))) = (0 : ZMod 5)) ∧
      ∀ e : E, f e ≠ (0 : ZMod 5)) :
    ∃ A : Finset V, ∀ X : Finset V,
      (5 : ℤ) * |((X ∩ A).card : ℤ) - ((X \ A).card : ℤ)| ≤ (3 : ℤ) * ((cutSet t h X).card : ℤ) := by
  obtain ⟨f, hcirc, hnz⟩ := hfull
  let ψ : E → ℤ := fun e => oddLift (f e)
  have hcast : ∀ e : E, (ψ e : ZMod 5) = f e := fun e => oddLift_cast (f e) (hnz e)
  have habs : ∀ e : E, |ψ e| ≤ 3 := fun e => oddLift_abs_le (f e)
  have hodd : ∀ e : E, ψ e % 2 = 1 := fun e => oddLift_mod_two (f e) (hnz e)
  have hval : ∀ v : V, biZ t h ψ v = 5 ∨ biZ t h ψ v = -5 := by
    intro v
    have hmod5 : ((biZ t h ψ v : ℤ) : ZMod 5) = 0 := by
      rw [biZ_cast_zmod5]
      simpa [hcast] using hcirc v
    have hdvd5 : (5 : ℤ) ∣ biZ t h ψ v :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (biZ t h ψ v) 5).mp hmod5
    have hmod2 : (biZ t h ψ v) % 2 = ((outDeg t v + inDeg h v : ℕ) : ℤ) % 2 := by
      have hdeg : ((outDeg t v + inDeg h v : ℕ) : ℤ) =
          ∑ e : E, ((if t e = v then (1 : ℤ) else 0) + (if h e = v then (1 : ℤ) else 0)) := by
        unfold outDeg inDeg
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_boole]
      rw [hdeg, biZ]
      have h2 : (2 : ℤ) ∣
          (∑ e : E, ((if t e = v then ψ e else 0) - (if h e = v then ψ e else 0))) -
          (∑ e : E, ((if t e = v then (1 : ℤ) else 0) + (if h e = v then (1 : ℤ) else 0))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro e _
        have ho := hodd e
        by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh] <;> omega
      omega
    have hbound : |biZ t h ψ v| ≤ 9 := by
      have hdeg3 : ((outDeg t v + inDeg h v : ℕ) : ℤ) = 3 := by exact_mod_cast hcubic v
      have hdegsum : ((outDeg t v + inDeg h v : ℕ) : ℤ) =
          ∑ e : E, ((if t e = v then (1 : ℤ) else 0) + (if h e = v then (1 : ℤ) else 0)) := by
        unfold outDeg inDeg
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_boole]
      calc
        |biZ t h ψ v|
            ≤ ∑ e : E, |(if t e = v then ψ e else 0) - (if h e = v then ψ e else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e : E, (3 : ℤ) * ((if t e = v then (1 : ℤ) else 0) + (if h e = v then (1 : ℤ) else 0)) := by
              apply Finset.sum_le_sum
              intro e _
              have he := habs e
              by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [ht, hh] <;>
                linarith [he, abs_nonneg (ψ e)]
        _ = (3 : ℤ) * ((outDeg t v + inDeg h v : ℕ) : ℤ) := by
              rw [← Finset.mul_sum, ← hdegsum]
        _ = 9 := by rw [hdeg3]; norm_num
    have hdeg3' : ((outDeg t v + inDeg h v : ℕ) : ℤ) = 3 := by exact_mod_cast hcubic v
    rw [hdeg3'] at hmod2
    obtain ⟨k, hk⟩ := hdvd5
    rw [hk] at hmod2 hbound ⊢
    have hk1 : k = 1 ∨ k = -1 := by
      have hkl : -9 ≤ 5 * k ∧ 5 * k ≤ 9 := abs_le.mp hbound
      omega
    rcases hk1 with rfl | rfl <;> omega
  let A : Finset V := Finset.univ.filter (fun v : V => biZ t h ψ v = 5)
  refine ⟨A, ?_⟩
  intro X
  have hsumL : ∑ v ∈ X, biZ t h ψ v = (5 : ℤ) * (((X ∩ A).card : ℤ) - ((X \ A).card : ℤ)) := by
    have hpt : ∀ v ∈ X, biZ t h ψ v = if v ∈ A then (5 : ℤ) else -5 := by
      intro v _
      by_cases hv : v ∈ A
      · simp only [hv, ↓reduceIte]
        exact (Finset.mem_filter.mp hv).2
      · simp only [hv, ↓reduceIte]
        have hne : biZ t h ψ v ≠ 5 := fun h5 => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h5⟩)
        exact (hval v).resolve_left hne
    rw [Finset.sum_congr rfl hpt]
    have hsplit := Finset.sum_filter_add_sum_filter_not X (fun v => v ∈ A) (fun v => if v ∈ A then (5 : ℤ) else -5)
    rw [← hsplit]
    have h1 : ∑ v ∈ X.filter (· ∈ A), (if v ∈ A then (5 : ℤ) else -5) = (5 : ℤ) * ((X ∩ A).card : ℤ) := by
      have hf : X.filter (· ∈ A) = X ∩ A := by ext v; simp
      rw [hf]
      calc
        ∑ v ∈ X ∩ A, (if v ∈ A then (5 : ℤ) else -5) = ∑ _v ∈ X ∩ A, (5 : ℤ) := by
          apply Finset.sum_congr rfl; intro v hv; simp [(Finset.mem_inter.mp hv).2]
        _ = (5 : ℤ) * ((X ∩ A).card : ℤ) := by simp [mul_comm]
    have h2 : ∑ v ∈ X.filter (· ∉ A), (if v ∈ A then (5 : ℤ) else -5) = -(5 : ℤ) * ((X \ A).card : ℤ) := by
      have hf : X.filter (· ∉ A) = X \ A := by ext v; simp
      rw [hf]
      calc
        ∑ v ∈ X \ A, (if v ∈ A then (5 : ℤ) else -5) = ∑ _v ∈ X \ A, (-5 : ℤ) := by
          apply Finset.sum_congr rfl; intro v hv; simp [(Finset.mem_sdiff.mp hv).2]
        _ = -(5 : ℤ) * ((X \ A).card : ℤ) := by simp [mul_comm]
    rw [h1, h2]
    ring
  have hsumR : |∑ v ∈ X, biZ t h ψ v| ≤ (3 : ℤ) * ((cutSet t h X).card : ℤ) := by
    rw [sum_biZ_eq_out_sub_in, cutSet_card_eq]
    calc
      |(∑ e ∈ outSet t h X, ψ e) - (∑ e ∈ inSet t h X, ψ e)|
          ≤ |∑ e ∈ outSet t h X, ψ e| + |∑ e ∈ inSet t h X, ψ e| := abs_sub _ _
      _ ≤ (∑ e ∈ outSet t h X, |ψ e|) + (∑ e ∈ inSet t h X, |ψ e|) := by
            exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _e ∈ outSet t h X, (3 : ℤ)) + (∑ _e ∈ inSet t h X, (3 : ℤ)) := by
            exact add_le_add (Finset.sum_le_sum (fun e _ => habs e)) (Finset.sum_le_sum (fun e _ => habs e))
      _ = (3 : ℤ) * (((outSet t h X).card + (inSet t h X).card : ℕ) : ℤ) := by
            simp; ring
  rw [hsumL, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 5)] at hsumR
  exact hsumR

/-! ### Integer Supply-Demand Flow Feasibility (Capacity C = 3) -/

private def resStep (C : ℤ) (y : E → ℤ) (u v : V) : Prop :=
  ∃ e : E, (t e = u ∧ h e = v ∧ y e < C) ∨ (h e = u ∧ t e = v ∧ 0 < y e)

private lemma exists_nodup_res_path {C : ℤ} {y : E → ℤ} {s w : V}
    (hreach : Relation.ReflTransGen (resStep t h C y) s w) :
    ∃ L : List V, L.Nodup ∧ L.head? = some s ∧ L.getLast? = some w ∧
      L.IsChain (resStep t h C y) := by
  classical
  -- First build any list path by induction on ReflTransGen
  have hpath : ∃ L : List V, L.head? = some s ∧ L.getLast? = some w ∧
      L.IsChain (resStep t h C y) := by
    induction hreach with
    | refl =>
      exact ⟨[s], rfl, rfl, List.isChain_singleton s⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, hhead, hlast, hch⟩ := ih
      refine ⟨L ++ [c], ?_, ?_, ?_⟩
      · cases L with
        | nil => simp at hhead
        | cons x xs => simpa using hhead
      · simp
      · cases L with
        | nil => simp at hhead
        | cons x xs =>
          rw [List.isChain_append]
          refine ⟨hch, List.isChain_singleton c, ?_⟩
          intro a ha d hd
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
          subst hd
          have ha' : a = b := by
            rw [hlast] at ha
            exact Option.some.inj ha.symm
          subst ha'
          exact hbc
  -- Take a shortest such list path; minimality forces Nodup!
  obtain ⟨L0, h0⟩ := hpath
  let P : ℕ → Prop := fun n =>
    ∃ L : List V, L.length = n ∧ L.head? = some s ∧ L.getLast? = some w ∧
      L.IsChain (resStep t h C y)
  have hex : ∃ n, P n := ⟨L0.length, L0, rfl, h0⟩
  let nmin := Nat.find hex
  obtain ⟨L, hlen, hhead, hlast, hch⟩ := Nat.find_spec hex
  refine ⟨L, ?_, hhead, hlast, hch⟩
  by_contra hnot
  -- If not Nodup, extract duplicate indices i < j with L[i] = L[j] and shortcut!
  rw [List.nodup_iff_injective_getElem] at hnot
  unfold Function.Injective at hnot
  push Not at hnot
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
    omega
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (hlt_or.symm) (hlt_or.resolve_left hlt)
  let L' := L.take i.val ++ L.drop j.val
  have hlen' : L'.length < L.length := by
    simp only [L', List.length_append, List.length_take, List.length_drop]
    have hi : i.val < L.length := i.isLt
    have hj : j.val < L.length := j.isLt
    omega
  have hhead' : L'.head? = some s := by
    by_cases hi0 : i.val = 0
    · simp only [L', hi0, List.take_zero, List.nil_append]
      have hhdL : L[0]'(by omega) = s := by
        cases L with
        | nil => simp at hhead
        | cons x xs => simpa using hhead
      have hdj : (L.drop j.val).head? = some (L[j.val]'j.isLt) := by
        rw [List.head?_drop]
        exact List.getElem?_eq_getElem j.isLt
      rw [hdj, ← hij_eq]
      have : L[i.val]'i.isLt = L[0]'(by omega) := by congr 1
      rw [this, hhdL]
    · have hne : L.take i.val ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        have hi : i.val < L.length := i.isLt
        omega
      rw [List.head?_append_of_ne_nil _ hne]
      cases L with
      | nil => simp at hhead
      | cons x xs =>
        have hi' : 0 < i.val := Nat.pos_of_ne_zero hi0
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        simpa [hk] using hhead
  have hlast' : L'.getLast? = some w := by
    have hne : L.drop j.val ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      have hj : j.val < L.length := j.isLt
      omega
    rw [List.getLast?_append_of_ne_nil _ hne]
    rw [List.getLast?_drop]
    have hj : j.val < L.length := j.isLt
    have : ¬ L.length ≤ j.val := by omega
    simp [this, hlast]
  have hch' : L'.IsChain (resStep t h C y) := by
    rw [List.isChain_append]
    refine ⟨hch.take i.val, hch.drop j.val, ?_⟩
    intro a ha b hb
    -- a is the last element of L.take i.val, b is the head of L.drop j.val = L[j] = L[i]
    have hi_pos : 0 < i.val := by
      by_contra h0
      have hi0 : i.val = 0 := by omega
      simp [hi0] at ha
    have ha_eq : a = L[i.val - 1]'(by omega) := by
      have hne : L.take i.val ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hgl : (L.take i.val).getLast? = some ((L.take i.val)[(L.take i.val).length - 1]'(by simp; omega)) := by
        rw [List.getLast?_eq_getElem?]
        exact List.getElem?_eq_getElem (by simp; omega)
      rw [hgl] at ha
      have hlen_take : (L.take i.val).length = i.val := List.length_take_of_le (le_of_lt i.isLt)
      have ha1 := Option.some.inj ha.symm
      rw [ha1]
      simp [hlen_take]
    have hb_eq : b = L[i.val]'i.isLt := by
      rw [List.head?_drop, List.getElem?_eq_getElem j.isLt] at hb
      have hb1 := Option.some.inj hb.symm
      rw [hb1, ← hij_eq]
    rw [ha_eq, hb_eq]
    rw [List.isChain_iff_getElem] at hch
    have := hch (i.val - 1) (by omega)
    have hidx : i.val - 1 + 1 = i.val := by omega
    simpa [hidx] using this
  have hlt_min : L'.length < nmin := by omega
  exact Nat.find_min hex hlt_min ⟨L', rfl, hhead', hlast', hch'⟩

private lemma augment_along_nodup_path {C : ℤ} {y : E → ℤ} {s w : V}
    (hy : ∀ e : E, 0 ≤ y e ∧ y e ≤ C)
    (L : List V) (hnodup : L.Nodup) (hhead : L.head? = some s) (hlast : L.getLast? = some w)
    (hch : L.IsChain (resStep t h C y)) :
    ∃ y' : E → ℤ, (∀ e : E, 0 ≤ y' e ∧ y' e ≤ C) ∧
      ∀ v : V, biZ t h y' v = biZ t h y v + (if v = s then 1 else 0) - (if v = w then 1 else 0) := by
  classical
  induction L generalizing s y with
  | nil => simp at hhead
  | cons u rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      refine ⟨y, hy, fun v => ?_⟩
      by_cases hv : v = u <;> simp [hv]
    | cons u' tail =>
      have hch_cons := List.isChain_cons_cons.mp hch
      have hstep : resStep t h C y u u' := hch_cons.1
      have hch_rest : (u' :: tail).IsChain (resStep t h C y) := hch_cons.2
      have hnodup_cons := List.nodup_cons.mp hnodup
      have hu_not_mem : u ∉ (u' :: tail) := hnodup_cons.1
      have hnodup_rest : (u' :: tail).Nodup := hnodup_cons.2
      have hlast_rest : (u' :: tail).getLast? = some w := by simpa using hlast
      obtain ⟨e0, he0⟩ := hstep
      -- First prove that e0 cannot be used anywhere in u' :: tail because u ∉ u' :: tail!
      -- Even simpler: modify y at e0 FIRST to get y1, check that resStep for y1 still holds on u' :: tail!
      let δ : ℤ := if t e0 = u ∧ h e0 = u' ∧ y e0 < C then 1 else -1
      have hδ : (t e0 = u ∧ h e0 = u' ∧ y e0 < C ∧ δ = 1) ∨
          (h e0 = u ∧ t e0 = u' ∧ 0 < y e0 ∧ δ = -1) := by
        by_cases hdir : t e0 = u ∧ h e0 = u' ∧ y e0 < C
        · left
          exact ⟨hdir.1, hdir.2.1, hdir.2.2, by simp [δ, hdir]⟩
        · right
          have hrev := he0.resolve_left hdir
          exact ⟨hrev.1, hrev.2.1, hrev.2.2, by simp [δ, hdir]⟩
      let y1 : E → ℤ := Function.update y e0 (y e0 + δ)
      have hy1 : ∀ e : E, 0 ≤ y1 e ∧ y1 e ≤ C := by
        intro e
        by_cases he : e = e0
        · subst he
          simp only [y1, Function.update_self]
          have hye := hy e
          rcases hδ with ⟨_, _, hlt, hδ1⟩ | ⟨_, _, hpos, hδm⟩
          · rw [hδ1]; omega
          · rw [hδm]; omega
        · simp only [y1, Function.update_of_ne he]
          exact hy e
      have hch1 : (u' :: tail).IsChain (resStep t h C y1) := by
        rw [List.isChain_iff_getElem] at hch_rest ⊢
        intro k hk
        have hstepk := hch_rest k hk
        obtain ⟨e, he⟩ := hstepk
        have he_ne : e ≠ e0 := by
          intro hEq
          subst hEq
          have ha_mem : (u' :: tail)[k]'(by omega) ∈ (u' :: tail) := List.getElem_mem _
          have hb_mem : (u' :: tail)[k + 1]'hk ∈ (u' :: tail) := List.getElem_mem _
          rcases hδ with ⟨ht0, hh0, _, _⟩ | ⟨hh0, ht0, _, _⟩
          · rcases he with ⟨ht1, hh1, _⟩ | ⟨hh1, ht1, _⟩
            · exact hu_not_mem (ht0 ▸ ht1 ▸ ha_mem)
            · exact hu_not_mem (ht0 ▸ ht1 ▸ hb_mem)
          · rcases he with ⟨ht1, hh1, _⟩ | ⟨hh1, ht1, _⟩
            · exact hu_not_mem (hh0 ▸ hh1 ▸ hb_mem)
            · exact hu_not_mem (hh0 ▸ hh1 ▸ ha_mem)
        refine ⟨e, ?_⟩
        simp only [y1, Function.update_of_ne he_ne]
        exact he
      have hbi1 : ∀ v : V, biZ t h y1 v =
          biZ t h y v + (if v = u then 1 else 0) - (if v = u' then 1 else 0) := by
        intro v
        have hsub : biZ t h y1 v - biZ t h y v =
            ((if t e0 = v then δ else 0) - (if h e0 = v then δ else 0)) := by
          unfold biZ
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single e0]
          · simp only [y1, Function.update_self]
            by_cases ht : t e0 = v <;> by_cases hh : h e0 = v <;> simp [ht, hh]
          · intro e _ hne
            simp [y1, Function.update_of_ne hne]
          · intro hmem; exact (hmem (Finset.mem_univ e0)).elim
        have hrhs : ((if t e0 = v then δ else 0) - (if h e0 = v then δ else 0)) =
            (if v = u then (1 : ℤ) else 0) - (if v = u' then 1 else 0) := by
          rcases hδ with ⟨ht0, hh0, _, hδ1⟩ | ⟨hh0, ht0, _, hδm⟩
          · rw [ht0, hh0, hδ1]
            grind
          · rw [ht0, hh0, hδm]
            grind
        linarith
      obtain ⟨y', hy', hbi'⟩ := ih hy1 hnodup_rest rfl hlast_rest hch1
      refine ⟨y', hy', fun v => ?_⟩
      rw [hbi' v, hbi1 v]
      ring

private def defect (d : V → ℤ) (y : E → ℤ) : ℕ :=
  ∑ v : V, (d v - biZ t h y v).toNat

private lemma exists_flow_of_cut_bound (C : ℤ) (hC : 0 ≤ C) (d : V → ℤ)
    (hsum0 : ∑ v : V, d v = 0)
    (hcut : ∀ X : Finset V, ∑ v ∈ X, d v ≤ C * ((outSet t h X).card : ℤ)) :
    ∃ y : E → ℤ, (∀ e : E, 0 ≤ y e ∧ y e ≤ C) ∧ ∀ v : V, biZ t h y v = d v := by
  have hmain : ∀ k : ℕ, ∀ y : E → ℤ, (∀ e : E, 0 ≤ y e ∧ y e ≤ C) →
      defect t h d y = k →
      ∃ y' : E → ℤ, (∀ e : E, 0 ≤ y' e ∧ y' e ≤ C) ∧ ∀ v : V, biZ t h y' v = d v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y hy hdef
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨y, hy, ?_⟩
        have hle : ∀ v : V, d v ≤ biZ t h y v := by
          intro v
          have h0 : (d v - biZ t h y v).toNat = 0 := by
            have := Finset.sum_eq_zero_iff.mp hdef v (Finset.mem_univ v)
            exact this
          omega
        have hsum_eq : ∑ v : V, (biZ t h y v - d v) = 0 := by
          rw [Finset.sum_sub_distrib, sum_biZ_univ, hsum0, sub_zero]
        have hge : ∀ v : V, 0 ≤ biZ t h y v - d v := fun v => by linarith [hle v]
        intro v
        have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hge u)).mp hsum_eq v (Finset.mem_univ v)
        linarith
      · have hpos : 0 < defect t h d y := by omega
        have hex_s : ∃ s : V, 0 < (d s - biZ t h y s).toNat := by
          by_contra hall
          push Not at hall
          have h0 : defect t h d y = 0 := by
            unfold defect
            apply Finset.sum_eq_zero
            intro v _
            have := hall v
            omega
          omega
        obtain ⟨s, hs_nat⟩ := hex_s
        have hs : biZ t h y s < d s := by omega
        let R : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen (resStep t h C y) s v)
        have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
        have hex_w : ∃ w ∈ R, d w < biZ t h y w := by
          by_contra hno
          push Not at hno
          have hstrict : ∑ v ∈ R, biZ t h y v < ∑ v ∈ R, d v := by
            apply Finset.sum_lt_sum
            · intro v hv; exact hno v hv
            · exact ⟨s, hsR, hs⟩
          have hout : ∀ e ∈ outSet t h R, y e = C := by
            intro e he
            simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
            have hlt : ¬ y e < C := by
              intro hlt
              have hte : Relation.ReflTransGen (resStep t h C y) s (t e) := (Finset.mem_filter.mp he.1).2
              have hhe : Relation.ReflTransGen (resStep t h C y) s (h e) :=
                Relation.ReflTransGen.tail hte ⟨e, Or.inl ⟨rfl, rfl, hlt⟩⟩
              exact he.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhe⟩)
            linarith [(hy e).2]
          have hin : ∀ e ∈ inSet t h R, y e = 0 := by
            intro e he
            simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
            have hpos_e : ¬ 0 < y e := by
              intro hpos_e
              have hhe : Relation.ReflTransGen (resStep t h C y) s (h e) := (Finset.mem_filter.mp he.2).2
              have hte : Relation.ReflTransGen (resStep t h C y) s (t e) :=
                Relation.ReflTransGen.tail hhe ⟨e, Or.inr ⟨rfl, rfl, hpos_e⟩⟩
              exact he.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hte⟩)
            linarith [(hy e).1]
          have hbiR : ∑ v ∈ R, biZ t h y v = C * ((outSet t h R).card : ℤ) := by
            rw [sum_biZ_eq_out_sub_in]
            rw [Finset.sum_congr rfl hout, Finset.sum_congr rfl hin]
            simp [mul_comm]
          linarith [hcut R]
        obtain ⟨w, hwR, hw⟩ := hex_w
        have hreach : Relation.ReflTransGen (resStep t h C y) s w := (Finset.mem_filter.mp hwR).2
        obtain ⟨L, hnodup, hhead, hlast, hch⟩ := exists_nodup_res_path t h hreach
        obtain ⟨y', hy', hbi'⟩ := augment_along_nodup_path t h hy L hnodup hhead hlast hch
        have hsw : s ≠ w := fun heq => by subst heq; linarith
        have hdef_lt : defect t h d y' < k := by
          rw [← hdef]
          unfold defect
          apply Finset.sum_lt_sum
          · intro v _
            rw [hbi' v]
            by_cases hvs : v = s
            · subst hvs; simp only [↓reduceIte, hsw]; omega
            · by_cases hvw : v = w
              · subst hvw; simp only [hvs, ↓reduceIte]; omega
              · simp only [hvs, hvw, ↓reduceIte]; omega
          · refine ⟨s, Finset.mem_univ s, ?_⟩
            rw [hbi' s]
            simp only [↓reduceIte, hsw]
            omega
        exact ih (defect t h d y') hdef_lt y' hy' rfl
  exact hmain (defect t h d (fun _ => 0)) (fun _ => 0) (fun _ => ⟨le_refl 0, hC⟩) rfl

private lemma backward_dir
    (hcubic : ∀ v : V, outDeg t v + inDeg h v = 3)
    (hbal : ∃ A : Finset V, ∀ X : Finset V,
      (5 : ℤ) * |((X ∩ A).card : ℤ) - ((X \ A).card : ℤ)| ≤ (3 : ℤ) * ((cutSet t h X).card : ℤ)) :
    ∃ f : E → ZMod 5,
      (∀ v : V, ∑ e : E, ((if t e = v then f e else (0 : ZMod 5)) -
        (if h e = v then f e else (0 : ZMod 5))) = (0 : ZMod 5)) ∧
      ∀ e : E, f e ≠ (0 : ZMod 5) := by
  obtain ⟨A, hA⟩ := hbal
  let b : V → ℤ := fun v => if v ∈ A then 5 else -5
  let r : V → ℤ := fun v => b v + 3 * ((outDeg t v : ℤ) - (inDeg h v : ℤ))
  have hr_even : ∀ v : V, 2 ∣ r v := by
    intro v
    have h3 : outDeg t v + inDeg h v = 3 := hcubic v
    dsimp only [r, b]
    by_cases hv : v ∈ A <;> simp only [hv, ↓reduceIte] <;> omega
  let d : V → ℤ := fun v => r v / 2
  have hd2 : ∀ v : V, 2 * d v = r v := fun v => Int.mul_ediv_cancel' (hr_even v)
  have hsum_b : ∀ X : Finset V, ∑ v ∈ X, b v = (5 : ℤ) * (((X ∩ A).card : ℤ) - ((X \ A).card : ℤ)) := by
    intro X
    have hsplit := Finset.sum_filter_add_sum_filter_not X (fun v => v ∈ A) b
    rw [← hsplit]
    have h1 : ∑ v ∈ X.filter (· ∈ A), b v = (5 : ℤ) * ((X ∩ A).card : ℤ) := by
      have hf : X.filter (· ∈ A) = X ∩ A := by ext v; simp
      rw [hf]
      calc
        ∑ v ∈ X ∩ A, b v = ∑ _v ∈ X ∩ A, (5 : ℤ) := by
          apply Finset.sum_congr rfl; intro v hv; simp [b, (Finset.mem_inter.mp hv).2]
        _ = (5 : ℤ) * ((X ∩ A).card : ℤ) := by simp [mul_comm]
    have h2 : ∑ v ∈ X.filter (· ∉ A), b v = -(5 : ℤ) * ((X \ A).card : ℤ) := by
      have hf : X.filter (· ∉ A) = X \ A := by ext v; simp
      rw [hf]
      calc
        ∑ v ∈ X \ A, b v = ∑ _v ∈ X \ A, (-5 : ℤ) := by
          apply Finset.sum_congr rfl; intro v hv; simp [b, (Finset.mem_sdiff.mp hv).2]
        _ = -(5 : ℤ) * ((X \ A).card : ℤ) := by simp [mul_comm]
    rw [h1, h2]; ring
  have hsum0 : ∑ v : V, d v = 0 := by
    have h2 : 2 * ∑ v : V, d v = ∑ v : V, r v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => hd2 v)
    have hcut_univ : (cutSet t h Finset.univ).card = 0 := by
      simp [cutSet]
    have hbu := hA Finset.univ
    rw [hcut_univ] at hbu
    simp only [Nat.cast_zero, mul_zero] at hbu
    have hb0 : ∑ v : V, b v = 0 := by
      rw [hsum_b Finset.univ]
      have habs0 : |((Finset.univ ∩ A).card : ℤ) - ((Finset.univ \ A).card : ℤ)| ≤ 0 := by linarith
      have heq0 := abs_nonpos_iff.mp habs0
      rw [heq0]; ring
    have hdeg0 : ∑ v : V, ((outDeg t v : ℤ) - (inDeg h v : ℤ)) = 0 := by
      rw [sum_outDeg_sub_inDeg t h Finset.univ]
      simp [outSet, inSet]
    have hr0 : ∑ v : V, r v = 0 := by
      simp only [r, Finset.sum_add_distrib, ← Finset.mul_sum, hb0, hdeg0]
      ring
    omega
  have hcut_d : ∀ X : Finset V, ∑ v ∈ X, d v ≤ (3 : ℤ) * ((outSet t h X).card : ℤ) := by
    intro X
    have h2 : 2 * ∑ v ∈ X, d v = ∑ v ∈ X, r v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => hd2 v)
    have hrX : ∑ v ∈ X, r v = (∑ v ∈ X, b v) + 3 * (((outSet t h X).card : ℤ) - ((inSet t h X).card : ℤ)) := by
      simp only [r, Finset.sum_add_distrib, ← Finset.mul_sum, sum_outDeg_sub_inDeg]
    have hbX : ∑ v ∈ X, b v ≤ (3 : ℤ) * (((outSet t h X).card : ℤ) + ((inSet t h X).card : ℤ)) := by
      have hX := hA X
      rw [cutSet_card_eq] at hX
      have hle := le_abs_self (((X ∩ A).card : ℤ) - ((X \ A).card : ℤ))
      rw [hsum_b X]
      push_cast at hX
      linarith
    omega
  obtain ⟨y, hy, hbiy⟩ := exists_flow_of_cut_bound t h 3 (by norm_num) d hsum0 hcut_d
  let ψ : E → ℤ := fun e => 2 * y e - 3
  let f : E → ZMod 5 := fun e => (ψ e : ZMod 5)
  refine ⟨f, ?_, ?_⟩
  · intro v
    have hbiψ : biZ t h ψ v = b v := by
      have hlin : biZ t h ψ v = 2 * biZ t h y v - 3 * ((outDeg t v : ℤ) - (inDeg h v : ℤ)) := by
        have hdeg : ((outDeg t v : ℤ) - (inDeg h v : ℤ)) = biZ t h (fun _ => 1) v := by
          unfold outDeg inDeg biZ
          rw [Finset.sum_sub_distrib]
          simp [Finset.sum_boole]
        rw [hdeg]
        unfold biZ
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro e _
        dsimp only [ψ]
        by_cases ht : t e = v <;> by_cases hh : h e = v <;> (simp [ht, hh]; try ring)
      rw [hlin, hbiy v, hd2 v]
      dsimp only [r]
      ring
    have hcast := biZ_cast_zmod5 t h ψ v
    rw [hbiψ] at hcast
    rw [← hcast]
    dsimp only [b]
    by_cases hv : v ∈ A
    · simp only [hv, ↓reduceIte]; decide
    · simp only [hv, ↓reduceIte]; decide
  · intro e
    dsimp only [f, ψ]
    have hye := hy e
    intro h0
    have hdvd : (5 : ℤ) ∣ 2 * y e - 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
    obtain ⟨k, hk⟩ := hdvd
    omega

end Helpers

end JaegerBalancedValuationProof

theorem Conjectures.FiveFlow.JaegerBalancedValuation : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Full : Prop := ∃ f : E → K, (∀ v : V, BI f v = (0 : K)) ∧ ∀ e : E, f e ≠ (0 : K)
    let Cut : Finset V → Finset E := fun S =>
      (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
    let Deg : V → ℕ := fun v =>
      ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
      ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card
    let Cubic : Prop := ∀ v : V, Deg v = 3
    Cubic → (Full ↔ ∃ A : Finset V, ∀ X : Finset V,
      (5 : ℤ) * |((X ∩ A).card : ℤ) - ((X \ A).card : ℤ)| ≤ (3 : ℤ) * ((Cut X).card : ℤ))) := by
  classical
  intro V E _ _ _ _ t h K BI Full Cut Deg Cubic hcubic
  constructor
  · exact JaegerBalancedValuationProof.forward_dir t h hcubic
  · exact JaegerBalancedValuationProof.backward_dir t h hcubic
