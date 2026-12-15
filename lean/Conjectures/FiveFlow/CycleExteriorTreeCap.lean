import Conjectures.FiveFlow.CycleExteriorTreeCap.TreeCap

theorem Conjectures.FiveFlow.CycleExteriorTreeCap : (by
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
  let Npole (nL mL : ℕ) (tL hL : Fin mL → Fin nL) (k : ℕ) (att : Fin k → Fin nL) (a : Fin k → K) : ℕ :=
    ((Finset.univ : Finset (Fin mL → K)).filter (fun f : Fin mL → K =>
      (∀ e : Fin mL, f e ≠ (0 : K)) ∧
      ∀ v : Fin nL, BI nL mL tL hL f v + (∑ i : Fin k, if att i = v then a i else (0 : K)) = (0 : K))).card
  let Prev (k : ℕ) (i : Fin k) : Fin k :=
    ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  let CycleExt (k : ℕ) (a : Fin k → K) : Prop :=
    ∃ f : Fin k → K, (∀ i : Fin k, f i ≠ (0 : K)) ∧ ∀ i : Fin k, f i - f (Prev k i) + a i = (0 : K)
  exact ∀ (n m k : ℕ) (t h : Fin m → Fin n),
    5 ≤ k → k ≤ 11 → Closed n m t h → Cubic n m t h → CycConn n m 6 t h →
    GirthGe n m k t h → ¬ GirthGe n m (k + 1) t h → ¬ Full n m t h →
    (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h') →
    ∃ (nL mL : ℕ) (tL hL : Fin mL → Fin nL) (att : Fin k → Fin nL),
      (∃ a : Fin k → K, (∀ i : Fin k, a i ≠ (0 : K)) ∧ (∑ i : Fin k, a i) = (0 : K) ∧
        1 ≤ Npole nL mL tL hL k att a) ∧
      (∀ a : Fin k → K, (∀ i : Fin k, a i ≠ (0 : K)) → (∑ i : Fin k, a i) = (0 : K) →
        CycleExt k a → Npole nL mL tL hL k att a = 0)) := by
  dsimp only
  intro n m k t h hk5 hk11 hcl hcu hcyc6 hgirth hng hnf hmin
  obtain ⟨nL, mL, tL, hL, att, ⟨a, ha_nz, ha_sum, hnp_ge⟩, hall⟩ :=
    Conjectures.FiveFlow.CycleExteriorTreeCapProof.cycle_exterior_tree_cap_proof
      n m k t h hk5 hk11
      (fun S => by
        convert hcl S using 2
        unfold Conjectures.FiveFlow.CycleExteriorTreeCapProof.Cut'
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun v => hcu v)
      (fun S ⟨g1, hne1, hsup1, hcirc1⟩ ⟨g2, hne2, hsup2, hcirc2⟩ => by
        convert hcyc6 S ⟨g1, hne1, hsup1, hcirc1⟩ ⟨g2, hne2, hsup2, hcirc2⟩ using 2
        unfold Conjectures.FiveFlow.CycleExteriorTreeCapProof.Cut'
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun g hcirc hne => by
        convert hgirth g hcirc hne using 2)
      (fun h => hng (fun g hc hn => by
        convert h g hc hn using 2))
      (fun ⟨f, hb, hz⟩ => hnf ⟨f, hb, hz⟩)
      (fun n' m' t' h' hn' hcl' hcu' => by
        have h1 : ∀ S : Finset (Fin n'),
            ((Finset.univ : Finset (Fin m')).filter (fun e : Fin m' => ¬ (t' e ∈ S ↔ h' e ∈ S))).card ≠ 1 := by
          intro S; convert hcl' S using 2
          unfold Conjectures.FiveFlow.CycleExteriorTreeCapProof.Cut'
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hmin n' m' t' h' hn' h1 (fun v => hcu' v))
  refine ⟨nL, mL, tL, hL, att, ⟨a, ha_nz, ha_sum, ?_⟩, fun b hb_nz hb_sum hb_ce => ?_⟩
  · convert hnp_ge using 1
    unfold Conjectures.FiveFlow.CycleExteriorTreeCapProof.Npole
    unfold Conjectures.FiveFlow.CycleExteriorTreeCapProof.BI'
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · convert hall b hb_nz hb_sum hb_ce using 1
    unfold Conjectures.FiveFlow.CycleExteriorTreeCapProof.Npole
    unfold Conjectures.FiveFlow.CycleExteriorTreeCapProof.BI'
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
