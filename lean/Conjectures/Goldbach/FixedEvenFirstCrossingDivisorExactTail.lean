import Mathlib
open Finset
set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.FixedEvenFirstCrossingDivisorExactTail : (by
  classical
  exact ∀ (P : Finset ℕ) (E z : ℝ), 1 ≤ E → 1 < z →
    (∀ p ∈ P, p.Prime ∧ (p : ℝ) < z) →
    let e := fun S : Finset ℕ => ∏ p ∈ S, p
    let l := fun S : Finset ℕ => (e S).minFac
    let hit := fun S : Finset ℕ => E < (e S : ℝ) ∧ ((e S / l S : ℕ) : ℝ) ≤ E
    let F := fun v : ℕ => P.filter (fun p => p ∣ v)
    (∀ S ∈ P.powerset, hit S → (e S : ℝ) < E*z) ∧
    (∀ D ∈ P.powerset, E < (e D : ℝ) →
      ∃! S : Finset ℕ, S ⊆ D ∧ hit S ∧ (∀ q ∈ D \ S, q < l S)) ∧
    (∀ (v : ℕ) (a : ℕ → ℂ), 0 < v →
      (∏ p ∈ F v, (1 + a p)) =
        (∑ S ∈ (F v).powerset.filter (fun S => (e S : ℝ) ≤ E), ∏ p ∈ S, a p) +
        (∑ S ∈ (F v).powerset.filter hit,
          (∏ p ∈ S, a p) * (∏ q ∈ (F (v/e S)).filter (fun q => q < l S), (1 + a q))))) := by
  classical
  intro P E z hE hz hp e l hit F
  have least {S : Finset ℕ} (hs : S ⊆ P) {p : ℕ} (h : p ∈ S) : l S ≤ p :=
    Nat.minFac_le_of_dvd (hp _ (hs h)).1.two_le (dvd_prod_of_mem (fun x => x) h)
  have inside {S : Finset ℕ} (hs : S ⊆ P) (he : E < (e S : ℝ)) : l S ∈ S := by
    have hne : e S ≠ 1 := by intro h; rw [h, Nat.cast_one] at he; exact he.not_ge hE
    have hpr : (l S).Prime := Nat.minFac_prime hne
    obtain ⟨p,hpS,hd⟩ := ((Nat.prime_iff.mp hpr).dvd_finsetProd_iff (fun x => x)).mp
      (show l S ∣ ∏ p ∈ S, p from Nat.minFac_dvd _)
    exact ((Nat.prime_dvd_prime_iff_eq hpr (hp p (hs hpS)).1).mp hd).symm ▸ hpS
  have mono {S T : Finset ℕ} (ht : T ⊆ P) (hs : S ⊆ T) : (e S : ℝ) ≤ e T := by
    have pos : 0 < e T := prod_pos fun p h => (hp p (ht h)).1.pos
    exact_mod_cast Nat.le_of_dvd pos (prod_dvd_prod_of_subset S T (fun x => x) hs)
  have eraseEq {S : Finset ℕ} (hs : S ⊆ P) (he : E < (e S : ℝ)) :
      e S / l S = e (S.erase (l S)) :=
    Nat.div_eq_of_eq_mul_left (hp _ (hs (inside hs he))).1.pos
      (prod_erase_mul S (fun x => x) (inside hs he)).symm
  let good := fun D S : Finset ℕ => S ⊆ D ∧ hit S ∧ (∀ q ∈ D \ S, q < l S)
  have existsGood (D : Finset ℕ) (hd : D ⊆ P) (he : E < (e D : ℝ)) :
      ∃ S, good D S := by
    induction D using Finset.strongInductionOn with
    | _ D ih =>
      by_cases h : (e (D.erase (l D)) : ℝ) ≤ E
      · refine ⟨D, Subset.rfl, ⟨he, ?_⟩, by simp⟩
        rwa [eraseEq hd he]
      have hd' := (erase_subset (l D) D).trans hd
      obtain ⟨S,hs,hh,hq⟩ := ih _ (erase_ssubset (inside hd he)) hd' (lt_of_not_ge h)
      refine ⟨S, hs.trans (erase_subset _ _), hh, ?_⟩
      intro q hq'
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hq'
      by_cases h3 : q = l D
      · subst q
        obtain ⟨hne,hm⟩ := mem_erase.mp (hs (inside (hs.trans hd') hh.1))
        exact lt_of_le_of_ne (least hd hm) (Ne.symm hne)
      exact hq q (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h3,h1⟩,h2⟩)
  have uniqueGood {D S T : Finset ℕ} (hd : D ⊆ P) (hs : good D S) (ht : good D T) :
      S = T := by
    have sub {U V : Finset ℕ} (hu : good D U) (hv : good D V) : U ⊆ V := by
      intro q hq
      by_contra hn
      have hlt := hv.2.2 q (mem_sdiff.mpr ⟨hu.1 hq,hn⟩)
      have ht' := hv.1.trans hd
      have hvu : V ⊆ U.erase (l U) := by
        intro p hm
        have hl := hlt.trans_le (least ht' hm)
        have hls := (least (hu.1.trans hd) hq).trans_lt hl
        refine mem_erase.mpr ⟨hls.ne', ?_⟩
        by_contra hh
        exact hls.not_ge (hu.2.2 p (mem_sdiff.mpr ⟨hv.1 hm,hh⟩)).le
      have h := hu.2.1.2
      rw [eraseEq (hu.1.trans hd) hu.2.1.1] at h
      exact hv.2.1.1.not_ge ((mono ((erase_subset _ _).trans (hu.1.trans hd)) hvu).trans h)
    exact Subset.antisymm (sub hs ht) (sub ht hs)
  refine ⟨?_, ?_, ?_⟩
  · intro S hs hh
    have hs' := mem_powerset.mp hs
    have hlt := (hp _ (hs' (inside hs' hh.1))).2
    have he : (e S : ℝ) = ↑(e S / l S : ℕ) * (l S : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel (show l S ∣ e S from Nat.minFac_dvd _)).symm
    rw [he]
    exact (mul_le_mul_of_nonneg_right hh.2 (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left hlt (by linarith))
  · intro D hd he
    obtain ⟨S,hs⟩ := existsGood D (mem_powerset.mp hd) he
    exact ⟨S,hs,fun T ht => uniqueGood (mem_powerset.mp hd) ht hs⟩
  · intro v a hv
    have fp : F v ⊆ P := filter_subset _ _
    have dv (S : Finset ℕ) (h : S ⊆ F v) : e S ∣ v := by
      induction S using Finset.induction_on with
      | empty => simp [e]
      | @insert p S hn ih =>
        have h1 := mem_filter.mp (h (mem_insert_self p S))
        have h2 : S ⊆ F v := (subset_insert _ _).trans h
        unfold e
        rw [prod_insert hn]
        refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h1.2 (ih h2)
        apply Nat.Coprime.symm
        exact Nat.Coprime.prod_left fun q hq =>
          (Nat.coprime_primes (hp _ (fp (h2 hq))).1 (hp _ h1.1).1).mpr
            (by rintro rfl; exact hn hq)
    let R := fun S => (F (v / e S)).filter (fun q => q < l S)
    have tailEq (S) (hs : S ⊆ F v) (q) : q ∈ R S ↔ q ∈ F v ∧ q < l S := by
      simp only [R,F,mem_filter,Nat.dvd_div_iff_mul_dvd (dv S hs)]
      constructor
      · exact fun ⟨⟨h,h'⟩,hl⟩ => ⟨⟨h,dvd_of_mul_left_dvd h'⟩,hl⟩
      · rintro ⟨⟨h,h'⟩,hl⟩
        refine ⟨⟨h,Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (dv S hs) h'⟩,hl⟩
        exact Nat.Coprime.prod_left fun p hm =>
          (Nat.coprime_primes (hp _ (fp (hs hm))).1 (hp _ h).1).mpr
            (hl.trans_le (least (hs.trans fp) hm)).ne'
    let Y := ((F v).powerset.filter hit).sigma (fun S => (R S).powerset)
    have info (S T) (h : (⟨S,T⟩ : Σ _ : Finset ℕ, Finset ℕ) ∈ Y) :
        S ∪ T ⊆ F v ∧ good (S ∪ T) S ∧ Disjoint S T := by
      obtain ⟨hs,ht⟩ := mem_sigma.mp h
      obtain ⟨hs',hh⟩ := mem_filter.mp hs
      have hsF := mem_powerset.mp hs'
      have ht' (q) (hq : q ∈ T) := (tailEq S hsF q).mp (mem_powerset.mp ht hq)
      refine ⟨union_subset hsF (fun q hq => (ht' q hq).1),
        ⟨subset_union_left, hh, ?_⟩, disjoint_left.mpr ?_⟩
      · intro q hq
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hq
        exact (ht' q ((mem_union.mp ha).resolve_left hb)).2
      · intro q hq hq'
        exact (ht' q hq').2.not_ge (least (hsF.trans fp) hq)
    rw [prod_one_add, ← sum_filter_add_sum_filter_not (F v).powerset
      (fun S => (e S : ℝ) ≤ E) (fun S => ∏ p ∈ S, a p)]
    congr 1
    symm
    simp_rw [prod_one_add,Finset.mul_sum]
    rw [sum_sigma']
    refine sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨S,T⟩ h
      obtain ⟨hm,hg,_⟩ := info S T h
      exact mem_filter.mpr ⟨mem_powerset.mpr hm,
        (hg.2.1.1.trans_le (mono (hm.trans fp) hg.1)).not_ge⟩
    · rintro ⟨S,T⟩ h ⟨U,V⟩ h' eq
      change S ∪ T = U ∪ V at eq
      obtain ⟨hm,hg,hd⟩ := info S T h
      obtain ⟨_,hg',hd'⟩ := info U V h'
      rw [← eq] at hg'
      have es := uniqueGood (hm.trans fp) hg hg'
      subst U
      have et := congrArg (fun W => W \ S) eq
      rw [union_sdiff_cancel_left hd,union_sdiff_cancel_left hd'] at et
      subst V
      rfl
    · intro D h
      obtain ⟨hm,he⟩ := mem_filter.mp h
      have hd := mem_powerset.mp hm
      obtain ⟨S,hs,hh,ht⟩ := existsGood D (hd.trans fp) (lt_of_not_ge he)
      refine ⟨⟨S,D \ S⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hs.trans hd),hh⟩,
        mem_powerset.mpr ?_⟩,union_sdiff_of_subset hs⟩
      intro q hq
      exact (tailEq S (hs.trans hd) q).mpr ⟨hd (mem_sdiff.mp hq).1,ht q hq⟩
    · rintro ⟨S,T⟩ h
      exact (prod_union (f := a) (info S T h).2.2).symm
