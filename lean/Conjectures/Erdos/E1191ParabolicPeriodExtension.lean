import Mathlib

private theorem period_criterion (p : ℕ) (τ : ℤ) (T : Finset ℤ) (hp : Nat.Prime p) (hlt : 2 < p) :
    let P := fun t : ℤ => τ + 4 * (p : ℤ) * t + t ^ 2 % (p : ℤ)
    let sidon := fun S : Finset ℤ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a < b → c < d → b - a = d - c → a = c ∧ b = d
    sidon (T.image P) ↔
      (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T,
        i < j → k < l → (p : ℤ) ∣ (j - i) → (p : ℤ) ∣ (l - k) →
        j - i = l - k → i = k ∧ j = l) := by
  classical
  intro P sidon
  let R := fun i : ℤ => i ^ 2 % (p : ℤ)
  have pos : 0 < (p : ℤ) := by omega
  have rlo (i : ℤ) : 0 ≤ R i := Int.emod_nonneg _ pos.ne'
  have rhi (i : ℤ) : R i < (p : ℤ) := Int.emod_lt_of_pos _ pos
  have diff (i j : ℤ) :
      P j - P i = 4 * (p : ℤ) * (j - i) + (R j - R i) := by
    dsimp only [P, R]
    ring
  have mono : StrictMono P := by
    intro i j hij
    have hmul := mul_le_mul_of_nonneg_left (show i + 1 ≤ j by omega) pos.le
    rw [← sub_pos, diff]
    linarith [rlo j, rhi i]
  have separate (i j k l : ℤ) (h : j - i < l - k) :
      P j - P i < P l - P k := by
    have hmul := mul_le_mul_of_nonneg_left (show j - i + 1 ≤ l - k by omega) pos.le
    rw [diff, diff]
    linarith [rlo i, rlo l, rhi j, rhi k]
  constructor
  · intro hs i hi j hj k hk l hl hij hkl hd hd' he
    have congr (m n : ℤ) (hdv : (p : ℤ) ∣ n - m) : R m = R n :=
      (Int.modEq_iff_dvd.mpr hdv).pow 2
    have heq : P j - P i = P l - P k := by
      rw [diff, diff, congr i j hd, congr k l hd', he, sub_self, sub_self]
    obtain ⟨h₁, h₂⟩ := hs _ (Finset.mem_image_of_mem P hi) _ (Finset.mem_image_of_mem P hj)
      _ (Finset.mem_image_of_mem P hk) _ (Finset.mem_image_of_mem P hl) (mono hij) (mono hkl) heq
    exact ⟨mono.injective h₁, mono.injective h₂⟩
  · intro hc a ha b hb c hc' d hd hab hcd he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
    have hij := mono.lt_iff_lt.mp hab
    have hkl := mono.lt_iff_lt.mp hcd
    have gap : j - i = l - k :=
      le_antisymm (le_of_not_gt fun h => (separate k l i j h).ne he.symm)
        (le_of_not_gt fun h => (separate i j k l h).ne he)
    have rdiff : R j - R i = R l - R k := by
      rw [diff, diff, gap] at he
      exact add_left_cancel he
    have hm (x y : ℤ) : R x - R y ≡ x ^ 2 - y ^ 2 [ZMOD (p : ℤ)] :=
      (Int.mod_modEq _ _).sub (Int.mod_modEq _ _)
    have hdiv : (p : ℤ) ∣ 2 * ((j - i) * (k - i)) := by
      have hm' := hm j i
      rw [rdiff] at hm'
      have hfac : l ^ 2 - k ^ 2 - (j ^ 2 - i ^ 2) = 2 * ((j - i) * (k - i)) := by
        rw [show l = k + (j - i) by omega]
        ring
      rw [← hfac]
      exact Int.modEq_iff_dvd.mp (hm'.symm.trans (hm l k))
    have hp' := Nat.prime_iff_prime_int.mp hp
    have hn : ¬ (p : ℤ) ∣ 2 := by
      intro hdv
      have hsmall : p ∣ 2 := Int.natCast_dvd_natCast.mp hdv
      exact (not_le_of_gt hlt) (Nat.le_of_dvd (by decide) hsmall)
    have hik : i = k := by
      rcases hp'.dvd_mul.mp ((hp'.dvd_mul.mp hdiv).resolve_left hn) with hper | hcross
      · exact (hc i hi j hj k hk l hl hij hkl hper (gap ▸ hper) gap).1
      rcases lt_trichotomy i k with h | h | h
      · have hcross' : (p : ℤ) ∣ l - j := by rwa [show l - j = k - i by omega]
        have e := hc i hi k hk j hj l hl h (by omega) hcross hcross' (by omega)
        exact (hij.ne e.1).elim
      · exact h
      · have hdv : (p : ℤ) ∣ i - k := by rwa [← neg_sub k i, dvd_neg]
        have hdv' : (p : ℤ) ∣ j - l := by rwa [show j - l = i - k by omega]
        have e := hc k hk i hi l hl j hj h (by omega) hdv hdv' (by omega)
        exact (hkl.ne e.1).elim
    exact ⟨congrArg P hik, congrArg P (show j = l by omega)⟩

private def uniqueSteps (p : ℕ) (S : Finset ℤ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
    i < j → k < l → (p : ℤ) ∣ (j - i) → (p : ℤ) ∣ (l - k) →
    j - i = l - k → i = k ∧ j = l

private theorem extendSteps (p : ℕ) (T : Finset ℤ)
    (neg : ∀ x ∈ T, x < 0) (base : uniqueSteps p T) :
    let I := Finset.Ico (0 : ℤ) (p : ℤ)
    let heavy := I.filter (fun c =>
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x % (p : ℤ) = c ∧ y % (p : ℤ) = c)
    let count := fun (S : Finset ℤ) (z : ℤ) => (S.filter (fun x => x < z)).card
    ∃ W : Finset ℤ, W ⊆ I ∧ uniqueSteps p (T ∪ W) ∧
      ∀ Z : Finset ℤ, Z ⊆ I → uniqueSteps p (T ∪ Z) →
        ∀ z : ℤ, count Z z ≤ count W z + count heavy z := by
  classical
  intro I heavy count
  let rep := fun c : ℤ => ∃ x ∈ T, x % (p : ℤ) = c
  let key := fun c : ℤ => if h : rep c then c - h.choose else -c
  let A := I.filter fun c => c ∉ heavy ∧ uniqueSteps p (insert c T)
  let W := A.filter fun c => ∀ b ∈ A, key b = key c → c ≤ b
  have subA : A ⊆ I := Finset.filter_subset _ _
  have subW : W ⊆ A := Finset.filter_subset _ _
  have residue (c : ℤ) (hc : c ∈ I) : c % (p : ℤ) = c :=
    Int.emod_eq_of_lt (Finset.mem_Ico.mp hc).1 (Finset.mem_Ico.mp hc).2
  have label {i c : ℤ} (hi : i ∈ T) (hc : c ∈ A) (hd : (p : ℤ) ∣ c - i) :
      key c = c - i := by
    have heq : i % (p : ℤ) = c := Eq.trans (Int.modEq_iff_dvd.mpr hd) (residue c (subA hc))
    have hr : rep c := ⟨i, hi, heq⟩
    have hx : hr.choose = i := by
      by_contra hn
      exact (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mpr
        ⟨subA hc, hr.choose, hr.choose_spec.1, i, hi, hn, hr.choose_spec.2, heq⟩)
    simp only [key, dite_eq_left hr, hx]
  have leftOld {i j : ℤ} (hi : i ∈ T ∪ W) (hj : j ∈ T ∪ W) (hlt : i < j)
      (hd : (p : ℤ) ∣ j - i) : i ∈ T := by
    rcases Finset.mem_union.mp hi with a|a
    · exact a
    have hi' := subA (subW a)
    rcases Finset.mem_union.mp hj with b|b
    · have := neg j b
      have := (Finset.mem_Ico.mp hi').1
      omega
    · have heq : i % (p : ℤ) = j % (p : ℤ) := Int.modEq_iff_dvd.mpr hd
      rw [residue i hi', residue j (subA (subW b))] at heq
      omega
  refine ⟨W, fun _ hc => subA (subW hc), ?_, ?_⟩
  · intro i hi j hj k hk l hl hij hkl hd hd' eq
    have a := leftOld hi hj hij hd
    have b := leftOld hk hl hkl hd'
    rcases Finset.mem_union.mp hj with c|c <;> rcases Finset.mem_union.mp hl with d|d
    · exact base i a j c k b l d hij hkl hd hd' eq
    · apply (Finset.mem_filter.mp (subW d)).2.2 i _ j _ k _ l _ hij hkl hd hd' eq <;>
        simp [a,b,c]
    · apply (Finset.mem_filter.mp (subW c)).2.2 i _ j _ k _ l _ hij hkl hd hd' eq <;>
        simp [a,b,d]
    · have e : key j = key l := by rw [label a (subW c) hd, label b (subW d) hd', eq]
      have := (Finset.mem_filter.mp c).2 l (subW d) e.symm
      have := (Finset.mem_filter.mp d).2 j (subW c) e
      omega
  intro Z hZ hgood z
  let B := Z.filter fun c => c < z ∧ c ∉ heavy
  have subset : B ⊆ A := by
    intro c hc
    obtain ⟨hcZ, _, hn⟩ := Finset.mem_filter.mp hc
    have sub : insert c T ⊆ T ∪ Z := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact Finset.mem_union_right _ hcZ
      · exact Finset.mem_union_left _ h
    exact Finset.mem_filter.mpr ⟨hZ hcZ, hn, fun i hi j hj k hk l hl =>
      hgood i (sub hi) j (sub hj) k (sub hk) l (sub hl)⟩
  have inj : Set.InjOn key ↑B := by
    intro c hc d hd eq
    have ci := subA (subset hc)
    have di := subA (subset hd)
    have cp := (Finset.mem_Ico.mp ci).1
    have dp := (Finset.mem_Ico.mp di).1
    have useRep (x : ℤ) (hx : x ∈ I) (h : rep x) :
        h.choose < x ∧ (p : ℤ) ∣ x - h.choose := by
      exact ⟨(neg _ h.choose_spec.1).trans_le (Finset.mem_Ico.mp hx).1,
        Int.modEq_iff_dvd.mp (h.choose_spec.2.trans (residue x hx).symm)⟩
    unfold key at eq
    by_cases u : rep c <;> by_cases v : rep d
    · rw [dite_eq_left u,dite_eq_left v] at eq
      exact (hgood _ (Finset.mem_union_left _ u.choose_spec.1)
        c (Finset.mem_union_right _ (Finset.mem_filter.mp hc).1)
        _ (Finset.mem_union_left _ v.choose_spec.1)
        d (Finset.mem_union_right _ (Finset.mem_filter.mp hd).1)
        (useRep c ci u).1 (useRep d di v).1 (useRep c ci u).2 (useRep d di v).2 eq).2
    · rw [dite_eq_left u, dite_eq_right v] at eq
      have := (useRep c ci u).1
      omega
    · rw [dite_eq_right u, dite_eq_left v] at eq
      have := (useRep d di v).1
      omega
    · simpa [u,v] using eq
  have covers : B.image key ⊆ (W.filter (fun x => x < z)).image key := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    let F := A.filter fun d => key d = key c
    have cf : c ∈ F := Finset.mem_filter.mpr ⟨subset hc,rfl⟩
    obtain ⟨d,hd,hm⟩ := Finset.exists_min_image F id ⟨c,cf⟩
    obtain ⟨da,de⟩ := Finset.mem_filter.mp hd
    have dw : d ∈ W := Finset.mem_filter.mpr ⟨da,fun b hb ek =>
      hm b (Finset.mem_filter.mpr ⟨hb,ek.trans de⟩)⟩
    have dc : d ≤ c := hm c cf
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr
      ⟨dw,dc.trans_lt (Finset.mem_filter.mp hc).2.1⟩,de⟩
  have hcard : B.card ≤ count W z := by
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_card covers).trans Finset.card_image_le
  have hs : Z.filter (fun x => x < z) ⊆ B ∪ heavy.filter (fun x => x < z) := by
    intro x hx
    obtain ⟨hx,hlt⟩ := Finset.mem_filter.mp hx
    by_cases hh : x ∈ heavy
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh,hlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hlt,hh⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hcard _))

theorem Conjectures.Erdos.E1191ParabolicPeriodExtension : (by
  classical
  exact ∀ (p : ℕ) (τ : ℤ) (T : Finset ℤ),
    let P := fun t : ℤ => τ + 4 * (p : ℤ) * t + t ^ 2 % (p : ℤ)
    let sidon := fun S : Finset ℤ =>
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a < b → c < d → b - a = d - c → a = c ∧ b = d
    let I := Finset.Ico (0 : ℤ) (p : ℤ)
    let heavy := I.filter (fun c =>
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x % (p : ℤ) = c ∧ y % (p : ℤ) = c)
    let count := fun (S : Finset ℤ) (z : ℤ) => (S.filter (fun x => x < z)).card
    Nat.Prime p → 2 < p →
    ((sidon (T.image P) ↔
      (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T,
        i < j → k < l → (p : ℤ) ∣ (j - i) → (p : ℤ) ∣ (l - k) →
        j - i = l - k → i = k ∧ j = l)) ∧
     ((∀ x ∈ T, x < 0) → sidon (T.image P) →
       ∃ W : Finset ℤ, W ⊆ I ∧ sidon ((T ∪ W).image P) ∧
         ∀ Z : Finset ℤ, Z ⊆ I → sidon ((T ∪ Z).image P) →
           ∀ z : ℤ, count Z z ≤ count W z + count heavy z))) := by
  classical
  intro p τ T P sidon I heavy count hp hlt
  have criterion (S : Finset ℤ) : sidon (S.image P) ↔ uniqueSteps p S :=
    period_criterion p τ S hp hlt
  refine ⟨criterion T, ?_⟩
  intro neg hT
  obtain ⟨W, sub, hw, bound⟩ := extendSteps p T neg ((criterion T).mp hT)
  exact ⟨W, sub, (criterion _).mpr hw, fun Z hZ hs => bound Z hZ ((criterion _).mp hs)⟩
