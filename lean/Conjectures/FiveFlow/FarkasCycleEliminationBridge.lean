import Conjectures.FiveFlow.BoundaryFlowSpan
import Conjectures.FiveFlow.CycleExteriorTreeCap
import Conjectures.FiveFlow.CycleBoundaryPrefixCriterion

theorem Conjectures.FiveFlow.FarkasCycleEliminationBridge : (by
  classical
  let K : Type := ZMod 5
  let BI (n m : ℕ) (t h : Fin m → Fin n) (f : Fin m → K) (x : Fin n) : K :=
    ∑ e : Fin m, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∃ f : Fin m → K, (∀ v : Fin n, BI n m t h f v = (0 : K)) ∧ ∀ e : Fin m, f e ≠ (0 : K)
  let Cut (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun e : Fin m => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 1
  let Deg (n m : ℕ) (t h : Fin m → Fin n) (v : Fin n) : ℕ :=
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => t e = v)).card +
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => h e = v)).card
  let Cubic (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ v : Fin n, Deg n m t h v = 3
  let Circ2 (n m : ℕ) (t h : Fin m → Fin n) (g : Fin m → ZMod 2) : Prop :=
    ∀ v : Fin n, (∑ e : Fin m, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Prop :=
    ∃ g : Fin m → ZMod 2, (∃ e : Fin m, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : Fin m, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 n m t h g
  let CycConn (n m : ℕ) (r : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), HasCycle n m t h S →
      HasCycle n m t h ((Finset.univ : Finset (Fin n)) \ S) → r ≤ (Cut n m t h S).card
  let GirthGe (n m : ℕ) (r : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ g : Fin m → ZMod 2, Circ2 n m t h g → (∃ e : Fin m, g e ≠ (0 : ZMod 2)) →
      r ≤ ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => g e ≠ (0 : ZMod 2))).card
  let IsPart2 (k : ℕ) (P : Finset (Finset (Fin k))) : Prop :=
    (∀ B ∈ P, 2 ≤ B.card) ∧
    (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
    (∀ i : Fin k, ∃ B ∈ P, i ∈ B)
  let PartInd (k : ℕ) (P : Finset (Finset (Fin k))) (a : Fin k → K) : ℤ :=
    if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)
  let NZ0 (k : ℕ) (a : Fin k → K) : Prop :=
    (∀ i : Fin k, a i ≠ (0 : K)) ∧ (∑ i : Fin k, a i) = (0 : K)
  let PrefixCard (k : ℕ) (a : Fin k → K) : ℕ :=
    ((Finset.univ : Finset (Fin k)).image
      (fun i : Fin k => ∑ j : Fin k, if j.val < i.val then a j else (0 : K))).card
  exact ∀ (n m k : ℕ) (t h : Fin m → Fin n),
    5 ≤ k → k ≤ 11 → Closed n m t h → Cubic n m t h → CycConn n m 6 t h →
    GirthGe n m k t h → ¬ Full n m t h →
    (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h') →
    (∃ y : (Fin k → K) → ℤ,
      (∀ P : Finset (Finset (Fin k)), IsPart2 k P →
        (∑ a : Fin k → K, if NZ0 k a then y a * PartInd k P a else (0 : ℤ)) = (0 : ℤ)) ∧
      (∀ a : Fin k → K, NZ0 k a → PrefixCard k a = 5 → (0 : ℤ) < y a)) →
    GirthGe n m (k + 1) t h) := by
  classical
  dsimp only
  intro n m k t h hk5 hk11 hcl hcu hcyc6 hgirth hnf hmin ⟨y, hy_orth, hy_pos⟩
  by_contra hng
  have htree := Conjectures.FiveFlow.CycleExteriorTreeCap
  dsimp only at htree
  obtain ⟨nL, mL, tL, hL, att, ⟨a₀, ha₀_nz, ha₀_sum, ha₀_np⟩, hall⟩ :=
    htree n m k t h hk5 hk11
      (fun S => by convert hcl S)
      (fun v => by convert hcu v)
      (fun S hS1 hS2 => by convert hcyc6 S (by convert hS1) (by convert hS2))
      (fun g hc hn => by convert hgirth g (by convert hc) hn)
      (fun h => hng (fun g hc hn => by convert h g (by convert hc) hn))
      (fun h => hnf (by convert h))
      (fun n' m' t' h' hn' hc' hu' => by
        convert hmin n' m' t' h' hn' (fun S => by convert hc' S) (fun v => by convert hu' v))
  let NpoleFn : (Fin k → ZMod 5) → ℕ := fun a =>
    ((Finset.univ : Finset (Fin mL → ZMod 5)).filter (fun f : Fin mL → ZMod 5 =>
      (∀ e : Fin mL, f e ≠ 0) ∧
      ∀ v : Fin nL,
        (∑ e : Fin mL, ((if tL e = v then f e else (0 : ZMod 5)) - (if hL e = v then f e else 0))) +
        (∑ i : Fin k, if att i = v then a i else 0) = 0)).card
  have hspan := Conjectures.FiveFlow.BoundaryFlowSpan
  dsimp only at hspan
  obtain ⟨c, hc_supp, hc_span⟩ := hspan (Fin nL) (Fin mL) tL hL k att
  have hS_zero : (∑ a : Fin k → ZMod 5,
      if (∀ i : Fin k, a i ≠ 0) ∧ (∑ i : Fin k, a i) = 0 then y a * (NpoleFn a : ℤ) else 0) = 0 := by
    have hstep1 : (∑ a : Fin k → ZMod 5,
        if (∀ i : Fin k, a i ≠ 0) ∧ (∑ i : Fin k, a i) = 0 then y a * (NpoleFn a : ℤ) else 0) =
        ∑ a : Fin k → ZMod 5, ∑ P : Finset (Finset (Fin k)),
          if (∀ i : Fin k, a i ≠ 0) ∧ (∑ i : Fin k, a i) = 0 then
            c P * (y a * (if ∀ B ∈ P, (∑ i ∈ B, a i) = (0 : ZMod 5) then (1 : ℤ) else 0))
          else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with ha
      · have hca := hc_span a ha.1 ha.2
        have hnp_eq : (NpoleFn a : ℤ) =
            ∑ P : Finset (Finset (Fin k)),
              c P * (if ∀ B ∈ P, (∑ i ∈ B, a i) = (0 : ZMod 5) then (1 : ℤ) else 0) := by
          refine Eq.trans ?_ hca
          norm_cast
        rw [hnp_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => by ring
      · simp
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_eq_zero fun P _ => ?_
    by_cases hcP : c P = 0
    · refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs <;> simp [hcP]
    · have hpart := hc_supp P hcP
      have horth := hy_orth P (by convert hpart)
      have hfactor : (∑ a : Fin k → ZMod 5,
          if (∀ i : Fin k, a i ≠ 0) ∧ (∑ i : Fin k, a i) = 0 then
            c P * (y a * (if ∀ B ∈ P, (∑ i ∈ B, a i) = (0 : ZMod 5) then (1 : ℤ) else 0))
          else 0) =
          c P * ∑ a : Fin k → ZMod 5,
            if (∀ i : Fin k, a i ≠ 0) ∧ (∑ i : Fin k, a i) = 0 then
              y a * (if ∀ B ∈ P, (∑ i ∈ B, a i) = (0 : ZMod 5) then (1 : ℤ) else 0)
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
      rw [hfactor]
      have horth' : (∑ a : Fin k → ZMod 5,
          if (∀ i : Fin k, a i ≠ 0) ∧ (∑ i : Fin k, a i) = 0 then
            y a * (if ∀ B ∈ P, (∑ i ∈ B, a i) = (0 : ZMod 5) then (1 : ℤ) else 0)
          else 0) = 0 := by
        convert horth using 1
      rw [horth', mul_zero]
  have hprefix_le : ∀ a : Fin k → ZMod 5,
      ((Finset.univ : Finset (Fin k)).image
        (fun i : Fin k => ∑ j : Fin k, if j.val < i.val then a j else 0)).card ≤ 5 := fun a => by
    have hsub : ((Finset.univ : Finset (Fin k)).image
        (fun i : Fin k => ∑ j : Fin k, if j.val < i.val then a j else 0)) ⊆ Finset.univ :=
      Finset.subset_univ _
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_univ, ZMod.card])
  have hcrit := Conjectures.FiveFlow.CycleBoundaryPrefixCriterion
  dsimp only at hcrit
  have hterm_nonneg : ∀ a : Fin k → ZMod 5,
      0 ≤ if (∀ i : Fin k, a i ≠ 0) ∧ (∑ i : Fin k, a i) = 0 then y a * (NpoleFn a : ℤ) else 0 := by
    intro a
    split_ifs with ha
    · by_cases hlt : ((Finset.univ : Finset (Fin k)).image
          (fun i : Fin k => ∑ j : Fin k, if j.val < i.val then a j else 0)).card < 5
      · have hce := (hcrit k a (by omega) ha.2).mp hlt
        have hnp0 := hall a ha.1 ha.2 (by convert hce)
        have hnp0' : NpoleFn a = 0 := by
          refine Eq.trans ?_ hnp0
          congr 1
        simp [hnp0']
      · have h5 : ((Finset.univ : Finset (Fin k)).image
            (fun i : Fin k => ∑ j : Fin k, if j.val < i.val then a j else 0)).card = 5 :=
          le_antisymm (hprefix_le a) (Nat.le_of_not_lt hlt)
        have hy_gt : 0 < y a := hy_pos a ha (by convert h5)
        exact mul_nonneg (le_of_lt hy_gt) (Int.natCast_nonneg _)
    · exact le_rfl
  have ha0_pos : 1 ≤ y a₀ * (NpoleFn a₀ : ℤ) := by
    have ha0_np' : 1 ≤ NpoleFn a₀ := by
      refine le_trans ha₀_np (le_of_eq ?_)
      congr 1
    have hnce : ¬ ∃ f : Fin k → ZMod 5, (∀ i : Fin k, f i ≠ 0) ∧
        ∀ i : Fin k, f i - f ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩ + a₀ i = 0 := by
      intro hce
      have hnp0 := hall a₀ ha₀_nz ha₀_sum (by convert hce)
      have hnp0' : NpoleFn a₀ = 0 := by
        refine Eq.trans ?_ hnp0
        congr 1
      omega
    have hnlt : ¬ ((Finset.univ : Finset (Fin k)).image
        (fun i : Fin k => ∑ j : Fin k, if j.val < i.val then a₀ j else 0)).card < 5 := fun hlt =>
      hnce (by convert (hcrit k a₀ (by omega) ha₀_sum).mp hlt)
    have h5 : ((Finset.univ : Finset (Fin k)).image
        (fun i : Fin k => ∑ j : Fin k, if j.val < i.val then a₀ j else 0)).card = 5 :=
      le_antisymm (hprefix_le a₀) (Nat.le_of_not_lt hnlt)
    have hy0_pos : 1 ≤ y a₀ := hy_pos a₀ ⟨ha₀_nz, ha₀_sum⟩ (by convert h5)
    have hnp0_pos : (1 : ℤ) ≤ (NpoleFn a₀ : ℤ) := by exact_mod_cast ha0_np'
    nlinarith
  have hle_sum : y a₀ * (NpoleFn a₀ : ℤ) ≤ ∑ a : Fin k → ZMod 5,
      if (∀ i : Fin k, a i ≠ 0) ∧ (∑ i : Fin k, a i) = 0 then y a * (NpoleFn a : ℤ) else 0 := by
    calc y a₀ * (NpoleFn a₀ : ℤ)
        = if (∀ i : Fin k, a₀ i ≠ 0) ∧ (∑ i : Fin k, a₀ i) = 0 then y a₀ * (NpoleFn a₀ : ℤ) else 0 := by
            simp [ha₀_nz, ha₀_sum]
      _ ≤ _ := Finset.single_le_sum (fun a _ => hterm_nonneg a) (Finset.mem_univ a₀)
  omega
