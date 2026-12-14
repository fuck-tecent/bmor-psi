import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

theorem Conjectures.Erdos.E1191WeightedShortLagPrefixCertificate : (by
  classical
  exact ∀ (U X H : ℕ) (B : Finset ℕ) (cost quota : ℕ → ℕ)
    (potential : ℕ → Finset ℕ → ℕ → ℕ),
    let pairs := fun (S : Finset ℕ) =>
      (S.product S).filter (fun z => z.1 < z.2)
    let lag := fun (z : ℕ × ℕ) => z.2 - z.1
    let old := (pairs B).image lag
    let recent := fun (t : ℕ) (S : Finset ℕ) => S.filter (fun a => t < a + H)
    let budget := ((Finset.Icc 1 H).filter (fun d => d ∉ old)).sum cost
    U ≤ X →
    potential U (recent U B) 0 = 0 →
    (∀ (t k : ℕ) (R : Finset ℕ), U ≤ t → t < X → quota (t + 1) ≤ k →
      potential (t + 1) (recent (t + 1) R) k ≤ potential t R k) →
    (∀ (t k : ℕ) (R : Finset ℕ), U ≤ t → t < X → quota (t + 1) ≤ k + 1 →
      (∀ b ∈ B, t + 1 - b ∉ old) →
      potential (t + 1) (recent (t + 1) (insert (t + 1) R)) (k + 1) ≤
        potential t R k + R.sum (fun a => cost (t + 1 - a))) →
    (∀ (R : Finset ℕ) (k : ℕ), quota X ≤ k → budget < potential X R k) →
    ¬ (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 X ∧
      A.filter (fun a => a ≤ U) = B ∧ Set.InjOn lag (pairs A : Set (ℕ × ℕ)) ∧
      ∀ t : ℕ, U ≤ t → t ≤ X → quota t ≤
        (A.filter (fun a => U < a ∧ a ≤ t)).card)) := by
  classical
  intro U X H B cost quota potential pairs lag old recent budget hUX hInit hSkip hTake hEnd
  rintro ⟨A, _hA, hB, hUnique, hQuota⟩
  let W := fun t => A.filter (fun a => a ≤ t ∧ t < a+H)
  let K := fun t => (A.filter (fun a => U < a ∧ a ≤ t)).card
  let allowed := (Finset.Icc 1 H).filter (fun d => d ∉ old)
  have inj (a b c d : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
      (hab : a < b) (hcd : c < d) (he : b-a=d-c) : b = d := by
    have h : (a,b) = (c,d) := hUnique
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,hd⟩,hcd⟩) he
    exact congrArg Prod.snd h
  have fresh (x : ℕ) (hx : x ∈ A) (hu : U < x) (a : ℕ) (ha : a ∈ A) (hlt : a < x) :
      x-a ∉ old := by
    intro h
    obtain ⟨⟨c,d⟩,hcd,he⟩ := Finset.mem_image.mp h
    obtain ⟨hm,hlt'⟩ := Finset.mem_filter.mp hcd
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hm
    rw [← hB] at hc hd
    have hdx := (Finset.mem_filter.mp hd).2
    have hed := inj c d a x (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1
      ha hx hlt' hlt he
    exact (Nat.not_le_of_gt hu) (hed ▸ hdx)
  -- Track the lags already charged, together with a realizing pair.
  have scan (t : ℕ) (hu : U ≤ t) (ht : t ≤ X) :
      ∃ D : Finset ℕ, D ⊆ allowed ∧
        (∀ d ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b ≤ t ∧ d = b-a) ∧
        potential t (W t) (K t) ≤ D.sum cost := by
    induction t, hu using Nat.le_induction with
    | base =>
      have hw : W U = recent U B := by
        rw [← hB]
        simp only [recent,W,Finset.filter_filter]
      have hk : K U = 0 := by
        apply Finset.card_eq_zero.mpr
        exact Finset.eq_empty_iff_forall_notMem.mpr fun a ha =>
          (Nat.not_le_of_gt (Finset.mem_filter.mp ha).2.1) (Finset.mem_filter.mp ha).2.2
      exact ⟨∅,Finset.empty_subset _,by simp,by rw [hw,hk,hInit];simp⟩
    | succ t hu ih =>
      obtain ⟨D,hD,hpair,hpay⟩ := ih (by omega)
      have hq := hQuota (t+1) (by omega) ht
      change quota (t+1) ≤ K (t+1) at hq
      have oldPairs (d) (hd : d ∈ D) :
          ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b ≤ t+1 ∧ d=b-a := by
        obtain ⟨a,ha,b,hb,hab,hbt,he⟩ := hpair d hd
        exact ⟨a,ha,b,hb,hab,by omega,he⟩
      by_cases hx : t+1 ∈ A
      · have hw : W (t+1) = recent (t+1) (insert (t+1) (W t)) := by
          ext a
          simp only [W,recent,Finset.mem_filter,Finset.mem_insert]
          by_cases he : a = t+1
          · subst a
            simp [hx]
          · simp only [he,false_or]
            constructor
            · rintro ⟨ha,h1,h2⟩
              exact ⟨⟨ha,by omega,by omega⟩,h2⟩
            · rintro ⟨⟨ha,h1,_⟩,h2⟩
              exact ⟨ha,by omega,h2⟩
        have hk : K (t+1) = K t + 1 := by
          have he : A.filter (fun a => U < a ∧ a ≤ t+1) =
              insert (t+1) (A.filter (fun a => U < a ∧ a ≤ t)) := by
            ext a
            simp only [Finset.mem_filter,Finset.mem_insert]
            by_cases ha : a = t+1
            · subst a; simp [hx,show U < t+1 by omega]
            · simp only [ha,false_or]
              exact and_congr_right fun _ => by omega
          unfold K
          rw [he,Finset.card_insert_of_notMem (by simp)]
        rw [hk] at hq
        have hmix (b) (hb : b ∈ B) : t+1-b ∉ old := by
          rw [← hB] at hb
          obtain ⟨ha,hle⟩ := Finset.mem_filter.mp hb
          exact fresh _ hx (by omega) b ha (by omega)
        let L := (W t).image (fun a => t+1-a)
        have hL : L ⊆ allowed := by
          intro d hd
          obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨ha',h1,h2⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),fresh _ hx (by omega) a ha' (by omega)⟩
        have hdis : Disjoint D L := by
          apply Finset.disjoint_left.mpr
          intro d hd hl
          obtain ⟨a,ha,b,hb,hab,hbt,he⟩ := hpair d hd
          obtain ⟨c,hc,hc'⟩ := Finset.mem_image.mp hl
          obtain ⟨hcA,hct,_⟩ := Finset.mem_filter.mp hc
          have := inj a b c (t+1) ha hb hcA hx hab (by omega) (by omega)
          omega
        have hc : L.sum cost = (W t).sum (fun a => cost (t+1-a)) := by
          apply Finset.sum_image
          intro a ha b hb he
          have := (Finset.mem_filter.mp ha).2.1
          have := (Finset.mem_filter.mp hb).2.1
          dsimp only at he
          omega
        refine ⟨D ∪ L, Finset.union_subset hD hL,?_,?_⟩
        · intro d hd
          rcases Finset.mem_union.mp hd with h|h
          · exact oldPairs d h
          obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
          obtain ⟨ha',h1,_⟩ := Finset.mem_filter.mp ha
          exact ⟨a,ha',t+1,hx,by omega,le_rfl,rfl⟩
        · rw [hk,hw,Finset.sum_union hdis,hc]
          exact (hTake t (K t) (W t) hu ht hq hmix).trans (Nat.add_le_add_right hpay _)
      · have hle (a : ℕ) (ha : a ∈ A) : a ≤ t+1 ↔ a ≤ t := by
          have : a ≠ t+1 := fun h => hx (h ▸ ha)
          omega
        have hw : W (t+1) = recent (t+1) (W t) := by
          ext a
          simp only [W,recent,Finset.mem_filter,and_assoc]
          exact and_congr_right fun ha => by rw [hle a ha];omega
        have hk : K (t+1) = K t := by
          unfold K
          exact congrArg Finset.card (Finset.filter_congr fun a ha => and_congr_right fun _ => hle a ha)
        rw [hk] at hq
        refine ⟨D,hD,oldPairs,?_⟩
        rw [hw,hk]
        exact (hSkip t (K t) (W t) hu ht hq).trans hpay
  obtain ⟨D,hD,_,hpay⟩ := scan X hUX le_rfl
  have hle : D.sum cost ≤ budget :=
    Finset.sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => Nat.zero_le _)
  exact (not_lt_of_ge (hpay.trans hle)) (hEnd (W X) (K X) (hQuota X hUX le_rfl))
