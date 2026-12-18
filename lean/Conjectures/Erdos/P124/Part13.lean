import Conjectures.Erdos.P124.Part12
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPBSplit
open Finset

def epbChoice (D : Finset ℕ) (k v y n r : ℕ) (E : Finset epLabel) :=
  E ⊆ epCoins D k y \ epCoins D k v ∧ epWeight E + r ≤ n ∧ n + r ≤ epWeight E + epbW D k v

lemma epb_shift {D : Finset ℕ} {k v y n r : ℕ} {E : Finset epLabel}
    (h : epbChoice D k v y n r E) (hv : v ≤ y) (hn : n ∉ epFS (epCoins D k y)) :
    n - epWeight E ∉ epFS (epCoins D k v) := by
  intro hh
  have he := h.2.1
  apply hn
  simpa only [Nat.sub_add_cancel (by omega : epWeight E ≤ n)] using
    ep_join (ep_mono D k hv) hh (show epWeight E ∈ epFS _ from ⟨E,h.1,rfl⟩)

lemma epb_excise {D : Finset ℕ} {k v y n r : ℕ} {c : epLabel}
    (hd : ∀ e ∈ D, 3 ≤ e) (hcv : epValue c = v) (hcy : c ∈ epCoins D k y)
    (hu : ∀ x : ℕ, v ≤ x → x + (if v < x then v else 0) + 2*r ≤ epbW D k x)
    (hn : r ≤ n) (hn' : n + r + v ≤ epbW D k y) :
    ∃ E, epbChoice D k v y n r E ∧ c ∉ E := by
  have hs : epCoins D k v ⊆ (epCoins D k y).erase c := by
    have hv : v < y := hcv ▸ ((ep_mem hd).mp hcy).2.2
    intro p hp
    exact mem_erase.mpr ⟨fun h => ((ep_mem hd).mp hp).2.2.ne ((congrArg epValue h).trans hcv),
      ep_mono D k hv.le hp⟩
  have hu' (p : epLabel) (hp : p ∈ (epCoins D k y).erase c \ epCoins D k v) :
      ∃ U ⊆ (epCoins D k y).erase c, (∀ b ∈ U, epValue b < epValue p) ∧
        epValue p + 2*r ≤ epWeight U := by
    obtain ⟨hp',hp''⟩ := mem_sdiff.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := (ep_mem hd).mp (mem_of_mem_erase hp')
    have hv : v ≤ epValue p := le_of_not_gt (fun h => hp'' ((ep_mem hd).mpr ⟨h₁,h₂,h⟩))
    have ht := hu (epValue p) hv
    refine ⟨(epCoins D k (epValue p)).erase c,erase_subset_erase _ (ep_mono D k h₃.le),
      fun b hb => ((ep_mem hd).mp (mem_of_mem_erase hb)).2.2,?_⟩
    unfold epbW at ht
    split at ht
    · rename_i h
      have hh := epb_erase_sum (show c ∈ epCoins D k (epValue p) from
        ep_mono D k (le_refl (epValue p)) ((ep_mem hd).mpr
          ⟨((ep_mem hd).mp hcy).1,((ep_mem hd).mp hcy).2.1,hcv.trans_lt h⟩))
      omega
    · rename_i h
      rw [erase_eq_of_notMem (fun hc' => h (hcv.symm.trans_lt ((ep_mem hd).mp hc').2.2))]
      exact ht
  have hh : n+r ≤ epWeight ((epCoins D k y).erase c) := by
    have hw := epb_erase_sum hcy
    unfold epbW at hn'
    omega
  obtain ⟨E,hE,h₁,h₂⟩ := epb_landing hs hu' n hn hh
  refine ⟨E,⟨?_,h₁,h₂⟩,fun h => (mem_erase.mp (mem_sdiff.mp (hE h)).1).1 rfl⟩
  intro a ha
  exact mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp (hE ha)).1,(mem_sdiff.mp (hE ha)).2⟩

lemma epb_force {D : Finset ℕ} {k v y n r : ℕ} {c : epLabel}
    (hd : ∀ e ∈ D, 3 ≤ e) (hcv : epValue c = v) (hcy : c ∈ epCoins D k y)
    (hu : ∀ x : ℕ, v ≤ x → x + (if v < x then v else 0) + 2*r ≤ epbW D k x)
    (hn : r + v ≤ n) (hn' : n + r + v ≤ epbW D k y) :
    ∃ E F, epbChoice D k v y n r E ∧ epbChoice D k v y n r F ∧ c ∉ E ∧ c ∈ F := by
  obtain ⟨E,hE,hcE⟩ := epb_excise hd hcv hcy hu (by omega : r ≤ n) hn'
  obtain ⟨F,hF,hcF⟩ := epb_excise hd hcv hcy hu
    (by omega : r ≤ n-v) (by omega)
  have he : epWeight (insert c F) = epValue c + epWeight F := sum_insert hcF
  obtain ⟨h₁,h₂,h₃⟩ := hF
  have hc : c ∈ epCoins D k y \ epCoins D k v :=
    mem_sdiff.mpr ⟨hcy,fun h => ((ep_mem hd).mp h).2.2.ne hcv⟩
  exact ⟨E,insert c F,hE,⟨insert_subset hc h₁,by omega,by omega⟩,hcE,mem_insert_self _ _⟩

lemma epb_class_insert {E : Finset epLabel} {c : epLabel} {b : ℕ}
    (hc : epwRoot c.1 = b) (h : c ∉ E) :
    epwClass (insert c E) b = epValue c + epwClass E b := by
  unfold epwClass epWeight
  rw [filter_insert,ite_eq_left hc,sum_insert (fun h' => h (mem_filter.mp h').1)]

lemma epb_replace {A E F : Finset epLabel} {c : epLabel} {b : ℕ}
    (hc : epwRoot c.1 = b) (he : E ⊆ A) (hf : F ⊆ A) (hcf : c ∈ F)
    (hh : epwClass E b = epwClass F b) :
    ∃ G ⊆ A, epWeight G = epWeight E ∧ epwClass G b = epwClass E b ∧ c ∈ G := by
  let U := E.filter (fun p => ¬epwRoot p.1 = b)
  let V := F.filter (fun p => epwRoot p.1 = b)
  have hd : Disjoint U V := disjoint_left.mpr
    fun _ hu hv => (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have hw : epWeight U + epwClass E b = epWeight E := by
    rw [add_comm]
    exact sum_filter_add_sum_filter_not E (fun p => epwRoot p.1 = b) epValue
  refine ⟨U ∪ V,union_subset ((filter_subset _ _).trans he) ((filter_subset _ _).trans hf),
    ?_,?_,mem_union_right _ (mem_filter.mpr ⟨hcf,hc⟩)⟩
  · rw [epb_weight_union hd,←hw,hh]
    rfl
  · have hV : (U ∪ V).filter (fun p => epwRoot p.1 = b) = V := by
      ext p
      simp only [U,V,mem_filter,mem_union]
      tauto
    rw [epwClass,hV,hh]
    rfl

lemma epb_toggle {D : Finset ℕ} {k v y n r b : ℕ} {c : epLabel} {E F : Finset epLabel}
    (hv : 1 < v) (hcv : epValue c = v) (hc : epwRoot c.1 = b)
    (hm : 2*v+2*r ≤ epbW D k v)
    (he : epbChoice D k v y n r E) (hf : epbChoice D k v y n r F)
    (hce : c ∉ E) (hcf : c ∈ F) (hh : epwClass E b = epwClass F b) :
    ∃ G, epbChoice D k v y n r G ∧ epwClass E b ≠ epwClass G b := by
  obtain ⟨he,h₁,h₂⟩ := he
  by_cases hn : epWeight E + r + v ≤ n
  · have hw : epWeight (insert c E) = epValue c + epWeight E := sum_insert hce
    refine ⟨insert c E,⟨insert_subset (hf.1 hcf) he,by omega,by omega⟩,?_⟩
    rw [epb_class_insert hc hce]
    omega
  obtain ⟨G,hG,hG',hG'',hcg⟩ := epb_replace hc he hf.1 hcf hh
  have hw := epb_erase_sum hcg
  refine ⟨G.erase c,⟨(erase_subset _ _).trans hG,by omega,by omega⟩,?_⟩
  have heq := epb_class_insert hc (notMem_erase c G)
  rw [insert_erase hcg] at heq
  omega

end EPBSplit

section EPBBranch
open Finset

lemma epb_single_bit {D : Finset ℕ} {k v b y : ℕ} {c : epLabel} {E F : Finset epLabel}
    (hd : ∀ e ∈ D, 3 ≤ e) (hcv : epValue c = v) (hc : epwRoot c.1 = b)
    (hu : ∀ e ∈ D, ∀ j : ℕ, k ≤ j → e^j = v → e=c.1)
    (hv : 1 < v) (hcd : c.1 ∈ D) (hs : epbSync D k v b)
    (he : E ⊆ epCoins D k y \ epCoins D k v) (hf : F ⊆ epCoins D k y \ epCoins D k v)
    (hce : c ∉ E) (hcf : c ∈ F) : epwClass E b ≠ epwClass F b := by
  have hb : 1 < b := hc ▸ (epw_root (by have := hd _ hcd; omega : 1 < c.1)).1
  have hne (p : epLabel) (hp : p.1 ∈ D ∧ k ≤ p.2 ∧ v ≤ epValue p)
      (h : p ≠ c) (h' : epValue p = v) : False := by
    have h₁ := hu p.1 hp.1 p.2 hp.2.1 h'
    have h₂ : c.1 ^ p.2 = c.1 ^ c.2 := by
      calc
        _ = p.1 ^ p.2 := by rw [h₁]
        _ = _ := h'.trans hcv.symm
    apply h
    exact Prod.ext h₁ (Nat.pow_right_injective (by have := hd _ hcd; omega : 1 < c.1) h₂)
  have he' := epb_sync_strong hd hs he (fun p hp => hne p (epb_wide hd he _ hp)
    (by rintro rfl; exact hce hp))
  have hs' := (erase_subset c F).trans hf
  have hf' := epb_sync_strong hd hs hs' (fun p hp => hne p (epb_wide hd hs' _ hp) (mem_erase.mp hp).1)
  have hu' := epb_class_insert hc (notMem_erase c F)
  rw [insert_erase hcf,hcv] at hu'
  intro h
  rw [h,hu'] at he'
  have hh := Nat.le_of_dvd (by omega : 0 < v) ((Nat.dvd_add_left hf').mp he')
  exact (lt_mul_of_one_lt_left (by omega : 0 < v) hb).not_ge hh

lemma epb_unscale {L x U y r : ℕ} (h : L*x + U ≤ L*y) (hl : 1 ≤ L) (hr : L*(2*r) ≤ U) :
    x + 2*r ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [Nat.mul_add]
  exact (Nat.add_le_add_left hr (L*x)).trans h

lemma epb_branch {D : Finset ℕ} {k y n r L U : ℕ}
    (hd : ∀ e ∈ D, 3 ≤ e) (hu : eaUsable D k L U) (hl : 1 ≤ L)
    (hu' : 4 ≤ U) (hr : L*(2*r) ≤ U) (hy : 2*U < y)
    (hn : 4*U ≤ n) (hn' : n + 4*U ≤ epbW D k y) :
    ∃ v, U ≤ 2*v ∧ v ≤ 2*U ∧ ∃ E F, epbChoice D k v y n r E ∧
      epbChoice D k v y n r F ∧ epbApart D k v E F := by
  obtain ⟨d,hd',i,hi,h₁,h₂,h₃,h₄,h₅⟩ := hu
  let c : epLabel := (d,i)
  let v := d^i
  let b := epwRoot d
  change U ≤ 2*v at h₁
  change v ≤ 2*U at h₂
  have hcv : epValue c = v := rfl
  have hc : epwRoot c.1 = b := rfl
  have hcy : c ∈ epCoins D k y := (ep_mem hd).mpr ⟨hd',hi,hcv.trans_lt (by omega)⟩
  have hv : 1 < v := by omega
  have hr' := (Nat.le_mul_of_pos_left (2*r) hl).trans hr
  have hsl (x : ℕ) (hx : v ≤ x) : x + (if v < x then v else 0) + 2*r ≤ epbW D k x :=
    epb_unscale (h₃ x hx) hl hr
  have hs : epbSync D k v b := epb_sync hd hd' h₅
  obtain ⟨E,F,he,hf,hce,hcf⟩ := epb_force hd hcv hcy hsl (by omega : r + v ≤ n) (by omega)
  refine ⟨v,h₁,h₂,E,?_⟩
  have hb : b ∈ D.image epwRoot := mem_image_of_mem epwRoot hd'
  by_cases hh : epwClass E b = epwClass F b
  · rcases h₄ with h|h
    · exact (epb_single_bit hd hcv hc h hv hd' hs he.1 hf.1 hce hcf hh).elim
    · obtain ⟨G,hG,hG'⟩ := epb_toggle hv hcv hc (epb_unscale h hl hr) he hf hce hcf hh
      exact ⟨G,he,hG,epb_apart hd hv hs hb he.1 hG.1 hG'⟩
  exact ⟨F,he,hf,epb_apart hd hv hs hb he.1 hf.1 hh⟩
end EPBBranch

section EPJMark
open Finset Filter
open scoped Classical

variable {D : Finset ℕ} {G j u v U L : ℕ}

def epjMark (D : Finset ℕ) (G j : ℕ) :=
  ∀ u : ℕ, j+G+5 ≤ u → ∀ t : ℤ, epkInterior D G u t →
    ∃ E ∈ epqHits D G j u t, ∃ F ∈ epqHits D G j u t, epbApart D 0 (2^j) E F

lemma epj_hits {E : Finset epLabel} {t : ℤ} :
    E ∈ epqHits D G j u t ↔ E ⊆ epqShell D j u ∧ epkInterior D G j (t - epWeight E) := by
  simp only [epqHits,mem_filter,mem_powerset]

lemma epj_aux (hd : ∀ d ∈ D, 3 ≤ d) (hv : 2^j ≤ v) (hv' : v ≤ 2^u) (ho : epkOk D G j)
    {t : ℤ} (ht : 0 ≤ t) {E : Finset epLabel}
    (he : epbChoice D 0 v (2^u) t.toNat (epkTrim G j) E) :
    ∃ A ⊆ epCoins D 0 v, E ∪ A ∈ epqHits D G j u t := by
  have hc : epkCentral (epCoins D 0 v) (epkTrim G j) (t - epWeight E) := by
    obtain ⟨_,h,h'⟩ := he
    unfold epbW at h'
    unfold epkCentral
    omega
  have hsub := ep_mono D 0 hv
  obtain ⟨A,hA,hA'⟩ := epk_landing_aux hsub (fun a ha => by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    obtain ⟨h₃,_,h₄⟩ := (ep_mem hd).mp h₁
    refine ⟨epCoins D 0 (epValue a), ep_mono _ _ h₄.le,
      fun _ hp => ((ep_mem hd).mp hp).2.2,ho _ ?_⟩
    exact le_of_not_gt (fun hl => h₂ ((ep_mem hd).mpr ⟨h₃,Nat.zero_le _,hl⟩))) hc
  refine ⟨A,hA.trans sdiff_subset,epj_hits.mpr ⟨union_subset ?_ ?_,?_⟩⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (he.1 hp)
    exact mem_sdiff.mpr ⟨h₁,fun h => h₂ (hsub h)⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hA hp)
    exact mem_sdiff.mpr ⟨ep_mono _ _ hv' h₁,h₂⟩
  · rw [epb_weight_union (epb_disj he.1 (hA.trans sdiff_subset)),Nat.cast_add,← sub_sub]
    exact hA'

lemma epj_mark (hd : ∀ d ∈ D, 3 ≤ d) (hu : eaUsable D 0 L U) (hl : 1 ≤ L)
    (hl' : L ≤ 2^G) (hj : 1 ≤ j) (h₁ : 2^(j+1) ≤ U) (h₂ : U < 2^(j+2))
    (ho : epkOk D G j) : epjMark D G j := by
  intro u hu' t ht
  have h₃ : 4*U ≤ epkTrim G u := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ ≤ 4*2^(j+2)*2^G := by gcongr
      _ = 2^(j+G+4) := by rw [pow_add _ (j+G),pow_add,pow_add]; ring
      _ ≤ 2^u := Nat.pow_le_pow_right (by decide) (by omega)
  have h₄ : epkTrim G u ≤ 2^u := Nat.div_le_self _ _
  have h₅ : L*(2*epkTrim G j) ≤ U := by
    rw [mul_left_comm]
    have h₆ : L*epkTrim G j ≤ 2^j :=
      (Nat.mul_le_mul_right _ hl').trans (Nat.mul_div_le _ _)
    rw [pow_succ] at h₁
    omega
  have h₆ : 4 ≤ U := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j+1)).trans h₁
  obtain ⟨ht₁,ht₂⟩ := ht
  change t+_ ≤ epbW D 0 (2^u) at ht₂
  obtain ⟨v,hv,hv',E,F,he,hf,b,hb,hb'⟩ := epb_branch (n:=t.toNat) (y:=2^u)
    hd hu hl h₆ h₅ (by omega) (by omega) (by omega)
  rw [pow_succ] at h₁
  have hm := ep_mono D 0 (by omega : 2^j ≤ v)
  obtain ⟨A,hA,hA'⟩ := epj_aux hd (by omega : 2^j ≤ v) (by omega) ho (by omega : 0 ≤ t) he
  obtain ⟨B,hB,hB'⟩ := epj_aux hd (by omega : 2^j ≤ v) (by omega) ho (by omega : 0 ≤ t) hf
  refine ⟨_,hA',_,hB',b,hb,fun X hX Y hY => ?_⟩
  rw [union_assoc,union_assoc]
  exact hb' _ (union_subset hA (hX.trans hm)) _ (union_subset hB (hY.trans hm))

end EPJMark

section EPJFew
open Finset Filter
open scoped Classical

variable {p q : ℕ → Prop} {r a : ℕ} {D : Finset ℕ}

def epjFew (p : ℕ → Prop) (r : ℕ) :=
  ∀ᶠ X in atTop, r * (eaSet (range (X+1)) p).card ≤ X

lemma epjFew.apply (h : epjFew p r) :
    ∀ᶠ X in atTop, ∀ S ⊆ range (X+1), (∀ i ∈ S, p i) → r * S.card ≤ X := by
  filter_upwards [h] with X hX
  intro S hs hp
  exact (Nat.mul_le_mul_left r (card_le_card
    (show S ⊆ eaSet (range (X+1)) p from fun i hi => ea_mem.mpr ⟨hs hi,hp i hi⟩))).trans hX

lemma epjFew.mono (h : epjFew p r) (hp : ∀ i, q i → p i) : epjFew q r := by
  filter_upwards [h.apply] with X hX
  exact hX _ (fun _ hi => (ea_mem.mp hi).1) (fun _ hi => hp _ (ea_mem.mp hi).2)

lemma epjFew.union (hp : epjFew p (2*r)) (hq : epjFew q (2*r)) :
    epjFew (fun i => p i ∨ q i) r := by
  filter_upwards [hp,hq] with X hx hy
  let S := range (X+1)
  have he : eaSet S (fun i => p i ∨ q i) ⊆ eaSet S p ∪ eaSet S q := by
    intro i hi
    obtain ⟨hi,h|h⟩ := ea_mem.mp hi
    · exact mem_union_left _ (ea_mem.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (ea_mem.mpr ⟨hi,h⟩)
  have hh := Nat.mul_le_mul_left r ((card_le_card he).trans (card_union_le _ _))
  rw [Nat.mul_add] at hh
  rw [Nat.mul_assoc] at hx hy
  unfold S at hh
  omega

lemma epjFew.finite (h : ∀ᶠ i in atTop, ¬p i) (r : ℕ) : epjFew p r := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (r*N)] with X hX
  have he : eaSet (range (X+1)) p ⊆ range N := by
    intro i hi
    exact mem_range.mpr (lt_of_not_ge (fun hh => hN i hh (ea_mem.mp hi).2))
  exact (Nat.mul_le_mul_left r ((card_le_card he).trans_eq (card_range _))).trans hX

lemma epjFew.eventually (hp : epjFew p (2*r)) (hq : ∀ᶠ i in atTop, q i → p i) :
    epjFew q r :=
  (hp.union (epjFew.finite (p:=fun i => ¬(q i → p i)) (by simpa using hq) _)).mono
    (fun _ h => or_iff_not_imp_right.mpr (fun hh => not_not.mp hh h))

lemma epjFew.good (h : epjFew (fun i => ¬p i) r) :
    ∀ᶠ X in atTop, ∃ S ⊆ range (X+1), r*X ≤ r*S.card + X ∧ ∀ i ∈ S, p i := by
  filter_upwards [h] with X hX
  let T := eaSet (range (X+1)) (fun i => ¬p i)
  have hT : T ⊆ range (X+1) := fun _ hi => (ea_mem.mp hi).1
  refine ⟨range (X+1) \ T,sdiff_subset,?_,fun i hi => ?_⟩
  · have hh := congrArg (r*·) (card_sdiff_add_card_eq_card hT)
    rw [card_range,Nat.mul_add,Nat.mul_add,Nat.mul_one] at hh
    change r*T.card ≤ X at hX
    omega
  · by_contra hn
    exact (mem_sdiff.mp hi).2 (ea_mem.mpr ⟨(mem_sdiff.mp hi).1,hn⟩)

lemma epj_ok_mono {G H j : ℕ} (h : G ≤ H) (ho : epkOk D G j) : epkOk D H j := by
  intro x hx
  have ht : epkTrim H j ≤ epkTrim G j :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (by positivity)
  have := ho x hx
  omega

lemma epj_few_blocked (ho : epkDescent D) (hr : 1 ≤ r) :
    ∃ G₀, ∀ G ≥ G₀, epjFew (fun j => ¬epkOk D G j) r := by
  obtain ⟨G₀,_,hG₀⟩ := ho (2*r) (by omega) 0
  refine ⟨G₀,fun G hG => ?_⟩
  filter_upwards [hG₀,eventually_ge_atTop (2*r)] with X hX hx
  obtain ⟨S,hS,hS',hS''⟩ := hX
  have he : eaSet (range (X+1)) (fun j => ¬ epkOk D G j) ⊆ range (X+1) \ S := by
    intro i hi
    obtain ⟨hi,h⟩ := ea_mem.mp hi
    exact mem_sdiff.mpr ⟨hi,fun hh => h (epj_ok_mono hG (hS'' i hh))⟩
  have hh := congrArg (r*·) (card_sdiff_add_card_eq_card hS)
  rw [card_range,Nat.mul_add,Nat.mul_add,Nat.mul_one] at hh
  rw [Nat.mul_assoc,Nat.mul_assoc] at hS'
  exact (Nat.mul_le_mul_left r (card_le_card he)).trans (by omega)

end EPJFew

section EPJAverage
open Finset Filter
open scoped Classical

variable {p q : ℕ → Prop} {r a b n h : ℕ}

noncomputable def epjVisits (p : ℕ → Prop) (h i : ℕ) :=
  (eaSet (Ico i (i+h)) p).card

lemma epj_visits (p : ℕ → Prop) (h i : ℕ) :
    epjVisits p h i = ∑ k ∈ range h, if p (i+k) then 1 else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  symm
  apply card_bij' (fun k _ => i+k) (fun j _ => j-i)
  · intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    exact ea_mem.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,
      Nat.add_lt_add_left (mem_range.mp hk) i⟩,hp⟩
  · intro j hj
    obtain ⟨hj,hp⟩ := ea_mem.mp hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le hl]⟩
  · intros; omega
  · intro j hj
    exact Nat.add_sub_of_le (mem_Ico.mp (ea_mem.mp hj).1).1

lemma epj_visits_sum (p : ℕ → Prop) (h X : ℕ) {S : Finset ℕ}
    (hs : S ⊆ range (X+1)) :
    ∑ i ∈ S, epjVisits p h i ≤ h * (eaSet (range (X+h+1)) p).card := by
  simp_rw [epj_visits]
  rw [sum_comm]
  apply (sum_le_card_nsmul _ _ _ (fun k hk => ?_)).trans
  · rw [card_range]; exact le_rfl
  · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply card_le_card_of_injOn (fun i => i+k)
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      have := mem_range.mp (hs hi)
      have := mem_range.mp hk
      exact ea_mem.mpr ⟨mem_range.mpr (by dsimp; omega),hp⟩
    · exact fun _ _ _ _ hij => Nat.add_right_cancel hij

lemma epjFew.average (hp : epjFew p (2*r*b)) (hh : 1 ≤ h)
    (hq : ∀ i, q i → h ≤ b * epjVisits p h i) : epjFew q r := by
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop (X₀+h)] with X hX
  let S := eaSet (range (X+1)) q
  let M := (eaSet (range (X+h+1)) p).card
  have he : 2*r*b*M ≤ X+h := hX₀ _ (by omega)
  have he' : r*b*M ≤ X := by rw [Nat.mul_assoc 2,Nat.mul_assoc 2] at he; omega
  have hh' : S.card*h ≤ b*(h*M) := by
    calc
      _ = ∑ _ ∈ S, h := by simp [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, b*epjVisits p h i := sum_le_sum (fun i hi => hq i (ea_mem.mp hi).2)
      _ ≤ _ := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left b (epj_visits_sum p h X (fun _ hi => (ea_mem.mp hi).1))
  apply Nat.le_of_mul_le_mul_right _ hh
  change r*S.card*h ≤ _
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left r hh').trans ((show r*(b*(h*M)) = r*b*M*h by ring).le.trans
    (Nat.mul_le_mul_right h he'))

lemma epjFew.shift (hp : epjFew p (2*r)) (h : ℕ) :
    epjFew (fun i => p (i+h)) r := by
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop (X₀+h)] with X hX
  have he : (eaSet (range (X+1)) (fun i => p (i+h))).card ≤
      (eaSet (range (X+h+1)) p).card := by
    apply card_le_card_of_injOn (fun i => i+h)
    · intro i hi
      obtain ⟨hi,hp⟩ := ea_mem.mp hi
      have := mem_range.mp hi
      exact ea_mem.mpr ⟨mem_range.mpr (by dsimp; omega),hp⟩
    · exact fun _ _ _ _ hij => Nat.add_right_cancel hij
  have hh := hX₀ (X+h) (by omega)
  rw [Nat.mul_assoc] at hh
  exact (Nat.mul_le_mul_left r he).trans (by omega)

lemma epjFew.back (hp : epjFew p (2*r)) (h : ℕ) :
    epjFew (fun i => p (i-h)) r := by
  let q := fun i => h ≤ i ∧ p (i-h)
  refine epjFew.eventually (p:=q) ?_ ?_
  · filter_upwards [hp] with X hX
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun i => i-h) ?_ ?_)) hX
    · intro i hi
      obtain ⟨hi,_,hp⟩ := ea_mem.mp hi
      exact ea_mem.mpr ⟨mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp hi)),hp⟩
    · intro i hi j hj he
      have := (ea_mem.mp hi).2.1
      have := (ea_mem.mp hj).2.1
      change i-h = j-h at he
      omega
  · filter_upwards [eventually_ge_atTop h] with i hi hq using ⟨hi,hq⟩

end EPJAverage

section EPJAlign
open Finset Filter

variable {D : Finset ℕ} {a L K r : ℕ}

def epjAlignment (D : Finset ℕ) (a K L : ℕ) :=
  ∀ r : ℕ, 1 ≤ r → ∃ p e : ℕ → Prop, epjFew e r ∧
    (∃ h : ℕ, 1 ≤ h ∧ ∀ t, h ≤ K * epjVisits p h t) ∧
    ∀ᶠ n in atTop, p n → ¬e n → eaUsable D 0 L (a^n)

lemma epj_alignment (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) :
    ∃ a K L, 2 ≤ a ∧ 1 ≤ K ∧ 1 ≤ L ∧ epjAlignment D a K L := by
  have hs' : 1 ≤ eaSigma D := by rw [ea_sigma]; exact_mod_cast hs
  have hD : D.Nonempty := by
    by_contra! h
    norm_num [h] at hs
  let a := D.min' hD
  let M := D.sup id
  have ha : a ∈ D := min'_mem _ _
  have ha' : 2 ≤ a := by have := hd _ ha; omega
  have h3 : D = {3,4,7} → a = 3 := by
    intro he
    exact le_antisymm (min'_le _ _ (by rw [he]; simp)) (hd _ ha)
  have hm (d : ℕ) (h : d ∈ D) : d ≤ M := le_sup (f:=id) h
  have hm' : 1 ≤ M := by have := hm _ ha; omega
  obtain ⟨H,δ,τ,ε,h,hmodel,hpow⟩ := eu_model_params hd hs hg ha' hm'
  obtain ⟨z,s,hwell,hr,hr'⟩ := eu_center hd hs' hg ha h3 h
  obtain ⟨L,hL⟩ := exists_nat_gt (2/τ)
  have hL' : (2:ℝ) ≤ (L+1:ℕ)*τ := by
    rw [← div_le_iff₀ h.ht]
    exact hL.le.trans (by exact_mod_cast Nat.le_succ L)
  have hev := eu_eventual (k:=0) hd hs' ha hm h hmodel hwell hr hr' hL'
  let C : ℝ := 2*(4*M)*a
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨d,hD',hind⟩ := ea_independent hg ha'
  have hd' : 2 ≤ d := by have := hd _ hD'; omega
  have hv : ∀ k : ℕ, 0 < k → k • eaRotation D a ≠ 0 := by
    intro k hk he
    exact ea_not_torsion ha' hd' hind k hk (congrFun he ⟨d,hD'⟩)
  obtain ⟨K,hK,hK'⟩ := ea_local _ hv ha' hC h.he h.he' hpow z
  refine ⟨a,4*K,L+1,ha',by omega,by omega,?_⟩
  intro r hr
  obtain ⟨B,_,hB⟩ := epk_few ha' hC (epk_escape ha' hd' hC hind) hr
  obtain ⟨N,hN⟩ := hK' B
  refine ⟨eaShort (eaRotation D a) a C ε H z B, epkNear (eaRay a d) a C B,?_,⟨4*(N+1),by omega,?_⟩,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with X hX
    exact hB X hX _ (fun _ hi => (ea_mem.mp hi).1) (fun _ hi => (ea_mem.mp hi).2)
  · intro t
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 (hN t _ (by omega))
  · filter_upwards [hev] with n hn hs hn'
    refine hn ⟨hs.1,fun m hm => ?_⟩
    rcases lt_or_ge m B with hh|hh
    · exact hs.2 _ (mem_Ico.mpr ⟨hm,hh⟩)
    by_contra! ht
    apply hn'
    exact ⟨m,hh,(norm_le_pi_norm ((n+m) • eaRotation D a) ⟨d,hD'⟩).trans ht⟩

end EPJAlign

section EPJIndex
open Finset Filter

def epjIndex (a n : ℕ) := Nat.log 2 (a^n) - 1

variable {a n m t h r : ℕ} {p q : ℕ → Prop}

lemma epj_index (ha : 2 ≤ a) (hn : 1 ≤ n) :
    n ≤ epjIndex a n + 1 ∧ epjIndex a n ≤ a*n ∧
    2^(epjIndex a n+1) ≤ a^n ∧ a^n < 2^(epjIndex a n+2) := by
  let j := Nat.log 2 (a^n)
  have he : a^n < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hx : n < j+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left ha n).trans_lt he)
  have hj : epjIndex a n + 1 = j := Nat.sub_add_cancel (by omega)
  have hl : 2^j ≤ a^n := Nat.pow_log_le_self _ (by positivity)
  have hy : j ≤ a*n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact hl.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  rw [show epjIndex a n+2 = j+1 by omega,hj]
  exact ⟨by omega,by omega,hl,he⟩

lemma epj_index_strict (ha : 2 ≤ a) (hn : 1 ≤ n) (hm : n < m) :
    epjIndex a n < epjIndex a m := by
  obtain ⟨_,_,hl,_⟩ := epj_index ha hn
  have hh : 2^(epjIndex a n+1+1) < 2^(epjIndex a m+2) := by
    rw [pow_succ]
    exact ((Nat.mul_le_mul hl ha).trans ((pow_succ a n).symm.le.trans
      (Nat.pow_le_pow_right (by omega) hm))).trans_lt (epj_index ha (by omega : 1 ≤ m)).2.2.2
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  omega

lemma epjFew.at_index (ha : 2 ≤ a) (hp : epjFew p (a*(2*r))) :
    epjFew (fun n => p (epjIndex a n)) r := by
  refine epjFew.eventually (p:=fun n => 1 ≤ n ∧ p (epjIndex a n)) ?_ ?_
  · obtain ⟨M,hM⟩ := eventually_atTop.1 hp.apply
    filter_upwards [eventually_ge_atTop M] with X hX
    let S := eaSet (range (X+1)) (fun n => 1 ≤ n ∧ p (epjIndex a n))
    have hj : Set.InjOn (epjIndex a) (S:Set ℕ) := by
      intro i hi j hj he
      rcases lt_trichotomy i j with hh|hh|hh
      · exact ((epj_index_strict ha (ea_mem.mp hi).2.1 hh).ne he).elim
      · exact hh
      · exact ((epj_index_strict ha (ea_mem.mp hj).2.1 hh).ne he.symm).elim
    have hh := hM (a*X) (hX.trans (Nat.le_mul_of_pos_left _ (by omega)))
      (S.image (epjIndex a)) (by
        intro j hj
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
        obtain ⟨hn,hn',_⟩ := ea_mem.mp hn
        exact mem_range.mpr (Nat.lt_succ_of_le ((epj_index ha hn').2.1.trans
          (Nat.mul_le_mul_left a (Nat.le_of_lt_succ (mem_range.mp hn)))))) (by
        intro j hj
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
        exact (ea_mem.mp hn).2.2)
    rw [card_image_of_injOn hj,Nat.mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  · filter_upwards [eventually_ge_atTop 1] with n hn h using ⟨hn,h⟩

lemma epjFew.at_clog (ha : 2 ≤ a) (hp : epjFew p (r*a)) :
    epjFew (fun j => p (epkIndex a 0 j)) r := by
  filter_upwards [hp.apply] with X hX
  let S := eaSet (range (X+1)) (fun j => p (epkIndex a 0 j))
  have hh := hX (S.image (epkIndex a 0)) (by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have hle : epkIndex a 0 j ≤ j := (Nat.clog_le_iff_le_pow ha).mpr
      ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_left ha j))
    exact mem_range.mpr (hle.trans_lt (mem_range.mp (ea_mem.mp hj).1))) (by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact (ea_mem.mp hj).2)
  rw [Nat.mul_assoc] at hh
  exact (Nat.mul_le_mul_left r (epk_index_count ha (S:=S) (G:=0) (fun _ _ => Nat.zero_le _))).trans hh

lemma epj_window (ha : 2 ≤ a)
    (hn : n ∈ Ico (epkIndex a 0 (t+1)) (epkIndex a 0 (t+1) + h)) :
    epjIndex a n ∈ Ico t (t+(1+a*(h+1))) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  let m := epkIndex a 0 (t+1)
  have he := epk_at (j:=t+1) ha (Nat.zero_le _)
  rw [Nat.sub_zero] at he
  have hm : 2^(t+1) ≤ a^n := he.1.trans (Nat.pow_le_pow_right (by omega) hl)
  have hn' : 1 ≤ n := by
    by_contra! h
    rw [show n = 0 by omega,pow_zero] at hm
    exact (Nat.one_lt_pow (by omega : t+1 ≠ 0) (by decide : 1 < 2)).not_ge hm
  obtain ⟨_,_,h₁,h₂⟩ := epj_index ha hn'
  have ht := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hm.trans_lt h₂)
  have hj : 2^(epjIndex a n+1) ≤ 2^(t+(1+a*(h+1))) := by
    calc
      _ ≤ a^n := h₁
      _ ≤ a^(m+h) := Nat.pow_le_pow_right (by omega) hu.le
      _ ≤ a*2^(t+1)*a^h := by rw [pow_add]; exact Nat.mul_le_mul_right _ he.2
      _ = 2^(t+1)*a^(h+1) := by rw [pow_succ]; ring
      _ ≤ 2^(t+1)*(2^a)^(h+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul,← pow_add,Nat.add_assoc]
  exact mem_Ico.mpr ⟨by omega,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hj⟩

end EPJIndex

section EPJFrequency
open Finset Filter
open scoped Classical

variable {p e f : ℕ → Prop} {D : Finset ℕ} {a L K G r h : ℕ}

def epjGap (p : ℕ → Prop) (h t : ℕ) := ∀ j ∈ Ico t (t+h), ¬p j

lemma epj_gap_few (hh : 1 ≤ h) (hs : ∀ t, h ≤ K * epjVisits p h t)
    (he : epjFew e (2*r*K)) (hf : ∀ n, p n → ¬f n → e n) : epjFew (epjGap f h) r := by
  refine he.average hh (fun i hi => (hs i).trans (Nat.mul_le_mul_left K (card_le_card ?_)))
  intro n hn
  obtain ⟨hn,hp⟩ := ea_mem.mp hn
  exact ea_mem.mpr ⟨hn,hf n hp (hi n hn)⟩

lemma epj_gap_clog (ha : 2 ≤ a)
    (hp : epjFew (epjGap (fun n => p (epjIndex a n)) h) (2*r*a)) :
    epjFew (epjGap p (1+a*(h+1))) r := by
  refine ((epjFew.at_clog ha hp).shift 1).mono (fun i hi n hn => hi _ (epj_window ha hn))

lemma epj_failure_sparse (hd : ∀ d ∈ D, 3 ≤ d) (ha : 2 ≤ a) (hl : 1 ≤ L)
    (hl' : L ≤ 2^G) (he : epjFew e (2*(2*r)))
    (hs : epjFew (fun n => ¬epkOk D G (epjIndex a n)) (2*(2*r)))
    (hu : ∀ᶠ n in atTop, p n → ¬e n → eaUsable D 0 L (a^n)) :
    epjFew (fun n => p n ∧ ¬epjMark D G (epjIndex a n)) r := by
  refine (he.union hs).eventually ?_
  filter_upwards [hu,eventually_ge_atTop 2] with n hn hn' hf
  by_contra! hh
  obtain ⟨h₁,_,h₂,h₃⟩ := epj_index ha (by omega : 1 ≤ n)
  exact hf.2 (epj_mark hd (hn hf.1 hh.1) hl hl' (by omega) h₂ h₃ hh.2)

theorem epj_frequent (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) (hr : 1 ≤ r) :
    ∃ G₀, ∀ G ≥ G₀, ∃ J : ℕ, 1 ≤ J ∧ epjFew (epjGap (epjMark D G) J) r := by
  obtain ⟨a,K,L,ha,hk,hl,hA⟩ := epj_alignment hd hs hg
  let R := 2*(2*r*a)*K
  obtain ⟨p,e,he,⟨h,hh,hh'⟩,hu⟩ := hA (2*(2*R)) (by unfold R; exact Nat.succ_le_iff.mpr (by positivity))
  obtain ⟨G₀,hG₀⟩ := epj_few_blocked (epk_descent hd hs hg)
    (r:=a*(2*(2*(2*R)))) (by unfold R; exact Nat.succ_le_iff.mpr (by positivity))
  refine ⟨G₀+L,fun G hG => ⟨1+a*(h+1),by omega,epj_gap_clog ha ?_⟩⟩
  have hL : L ≤ 2^G := (by omega : L ≤ G).trans Nat.lt_two_pow_self.le
  exact epj_gap_few hh hh' (epj_failure_sparse hd ha hl hL he
    (epjFew.at_index ha (hG₀ G (by omega))) hu) (fun _ hp hf => ⟨hp,hf⟩)

end EPJFrequency

section EPJMass
open Finset Filter
open scoped Classical

variable {D : Finset ℕ} {w : epgWeight} {A K a C : ℝ} {i j u H : ℕ} {t : ℤ}

lemma epj_concat (h : i ≤ j) (h' : j ≤ u) {E F : Finset epLabel}
    (he : E ⊆ epqShell D i j) (hf : F ⊆ epqShell D j u) :
    E ∪ F ⊆ epqShell D i u ∧ Disjoint F (epgCut D j) ∧ Disjoint E F := by
  have hd : Disjoint F (epgCut D j) := disjoint_left.mpr
    (fun _ hp => (mem_sdiff.mp (hf hp)).2)
  exact ⟨union_subset (he.trans (sdiff_subset_sdiff (epg_cut_mono _ h') (Subset.refl _)))
    (hf.trans (sdiff_subset_sdiff (Subset.refl _) (epg_cut_mono _ h))),hd,
    hd.symm.mono_left (he.trans sdiff_subset)⟩

lemma epj_mass_cut (hw : epgRegular D w A) (h : i ≤ j) (h' : j ≤ u) :
    epqTotalMass D w i u ≤ A * (epqTotalMass D w i j * epqTotalMass D w j u) := by
  have he : epqShell D i j ⊆ epqShell D i u :=
    sdiff_subset_sdiff (epg_cut_mono _ h') (Subset.refl _)
  have he' : epqShell D i u \ epqShell D i j = epqShell D j u := by
    apply Finset.ext
    intro x
    have hh : x ∈ epgCut D i → x ∈ epgCut D j := fun h' => epg_cut_mono _ h h'
    constructor
    · intro hx
      obtain ⟨hh,hk⟩ := mem_sdiff.mp hx
      obtain ⟨hu,hi⟩ := mem_sdiff.mp hh
      exact mem_sdiff.mpr ⟨hu,fun hj => hk (mem_sdiff.mpr ⟨hj,hi⟩)⟩
    · intro hx
      obtain ⟨hu,hj⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,mt hh hj⟩,fun h => hj (mem_sdiff.mp h).1⟩
  unfold epqTotalMass
  rw [epq_expand he,he']
  unfold epqMass
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro E he
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro F hf
  exact hw.high j E F ((mem_powerset.mp he).trans sdiff_subset)
    (epj_concat h h' (mem_powerset.mp he) (mem_powerset.mp hf)).2.1

lemma epj_hit_sum (hw : epgRegular D w A) (h : i ≤ j) (h' : j ≤ u)
    {S : Finset (Finset epLabel)} (hs : S ⊆ (epqShell D j u).powerset) :
    ∑ F ∈ S, (∑ E ∈ epqHits D H i j (t - epWeight F), w E)*w F ≤
      A * ∑ U ∈ epqHits D H i u t, w U := by
  let T (F : Finset epLabel) := epqHits D H i j (t - epWeight F)
  let Z := S.sigma T
  let f (z : Σ _ : Finset epLabel, Finset epLabel) := z.2 ∪ z.1
  have hv (z : Σ _ : Finset epLabel, Finset epLabel) (hz : z ∈ Z) :
      z.2 ⊆ epqShell D i j ∧ z.1 ⊆ epqShell D j u ∧
        epkInterior D H i (t - epWeight z.1 - epWeight z.2) := by
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    exact ⟨(epj_hits.mp h₂).1,mem_powerset.mp (hs h₁),(epj_hits.mp h₂).2⟩
  have hs' : Z.image f ⊆ epqHits D H i u t := by
    intro U hU
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hU
    obtain ⟨he,hf,hx⟩ := hv _ hz
    obtain ⟨h₁,_,h₃⟩ := epj_concat h h' he hf
    refine epj_hits.mpr ⟨h₁,?_⟩
    unfold f
    rw [epb_weight_union h₃,Nat.cast_add,add_comm (epWeight z.2:ℤ),← sub_sub]
    exact hx
  have hi : Set.InjOn f (↑Z) := by
    have hinv (z : Σ _ : Finset epLabel, Finset epLabel) (hz : z ∈ Z) :
        (⟨f z \ epgCut D j,f z ∩ epgCut D j⟩ : Σ _ : Finset epLabel, Finset epLabel) = z := by
      obtain ⟨he,hf,_⟩ := hv _ hz
      have hh := (epj_concat h h' he hf).2.1
      unfold f
      rw [epg_sdiff_eq (he.trans sdiff_subset) hh,epg_inter_eq (he.trans sdiff_subset) hh]
    intro x hx y hy he
    rw [← hinv x hx,← hinv y hy,he]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs' (fun U _ _ => hw.nonneg U)) hw.Apos.le)
  rw [sum_image hi,mul_sum]
  unfold Z
  rw [sum_sigma]
  apply sum_le_sum
  intro F hF
  rw [sum_mul]
  apply sum_le_sum
  intro E hE
  have he := (epj_hits.mp hE).1
  exact hw.low j E F (he.trans sdiff_subset)
    (epj_concat h h' he (mem_powerset.mp (hs hF))).2.1

lemma epj_success_nn (hw : epgRegular D w A) (i j H : ℕ) (t : ℤ) :
    0 ≤ epqSuccess D w H i j t :=
  div_nonneg (sum_nonneg (fun _ _ => hw.nonneg _)) (epq_mass_positive hw _ _).le

lemma epj_success_min (hw : epgRegular D w A) (h : i ≤ j) (h' : j ≤ u)
    {S : Finset (Finset epLabel)} (hs : S ⊆ (epqShell D j u).powerset)
    {R : ℝ} (hr : 0 ≤ R) (hR : ∀ F ∈ S, R ≤ epqSuccess D w H i j (t-epWeight F)) :
    R * ((∑ F ∈ S, w F) / epqTotalMass D w j u) ≤ A^2 * epqSuccess D w H i u t := by
  have ha := hw.Apos
  have hpos := epq_mass_positive hw i u
  have hpos' := epq_mass_positive hw j u
  have hpos'' := epq_mass_positive hw i j
  rw [epqSuccess,← mul_div_assoc (A^2),le_div_iff₀ hpos]
  calc
    _ ≤ R * ((∑ F ∈ S, w F) / epqTotalMass D w j u) *
        (A * (epqTotalMass D w i j * epqTotalMass D w j u)) :=
      mul_le_mul_of_nonneg_left (epj_mass_cut hw h h')
        (mul_nonneg hr (div_nonneg (sum_nonneg (fun _ _ => hw.nonneg _)) hpos'.le))
    _ = A * ∑ F ∈ S, (R * epqTotalMass D w i j) * w F := by
      rw [← mul_sum]; field_simp
    _ ≤ A * ∑ F ∈ S, (∑ E ∈ epqHits D H i j (t - epWeight F), w E)*w F := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum (fun F hF => ?_)) ha.le
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos'').mp (hR F hF)) (hw.nonneg F)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (epj_hit_sum hw h h' hs) ha.le).trans_eq (by ring)

end EPJMass

section EPJControl
open Finset Filter
open scoped Classical

structure epjControl (D : Finset ℕ) (w : epgWeight) (K : ℝ) : Prop where
  one : 1 ≤ K
  nn : ∀ i j H t, 0 ≤ epqSuccess D w H i j t
  stop : ∀ {i H t}, epkInterior D H i t → epqSuccess D w H i i t = 1
  force : ∀ {i j u H : ℕ}, i ≤ j → j ≤ u → ∀ t : ℤ, ∀ F ⊆ epqShell D j u,
    epqSuccess D w H i j (t - epWeight F) ≤ K^(u-j) * epqSuccess D w H i u t
  select : ∀ {i j u H G : ℕ}, i ≤ j → j ≤ u → ∀ {t : ℤ} {B : ℝ}, 0 < B →
    1 ≤ B * epqSuccess D w G j u t →
    ∃ F ∈ epqHits D G j u t,
      epqSuccess D w H i j (t - epWeight F) ≤ K * B * epqSuccess D w H i u t

variable {D : Finset ℕ} {w : epgWeight} {A K a C : ℝ} {i j u G H : ℕ} {t : ℤ}

lemma epj_force (hw : epgRegular D w A) (hf : epkFloor D w K)
    (hg : epqGrowth D w a C) (ha : 1 < a) (h : i ≤ j) (h' : j ≤ u)
    (t : ℤ) {F : Finset epLabel} (hF : F ⊆ epqShell D j u) :
    epqSuccess D w H i j (t - epWeight F) ≤
      (A^2*C*(2*a*K))^(u-j) * epqSuccess D w H i u t := by
  rcases h'.eq_or_lt with h'|h'
  · subst u
    have hl : F = ∅ := by simpa [epqShell] using hF
    simp [hl,epWeight]
  let R := epqSuccess D w H i j (t - epWeight F)
  let P := epqSuccess D w H i u t
  let M := epqTotalMass D w j u
  have he : R * (w F / M) ≤ A^2 * P := by
    have hh := epj_success_min (H:=H) (t:=t) hw h h'.le
      (singleton_subset_iff.mpr (mem_powerset.mpr hF)) (R:=R)
      (epj_success_nn hw _ _ _ _) (by simp [R])
    rw [sum_singleton] at hh
    exact hh
  have hR : 0 ≤ R := epj_success_nn hw _ _ _ _
  have hP : 0 ≤ P := epj_success_nn hw _ _ _ _
  have hM : 0 < M := epq_mass_positive hw _ _
  have hK := zero_lt_one.trans_le hf.1
  have hh : A^2*C ≤ (A^2*C)^(u-j) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hw.one) hg.1) (by omega)
  rw [← mul_div_assoc,div_le_iff₀ hM] at he
  calc
    R ≤ R * (K^(u-j)*w F) := le_mul_of_one_le_right hR (hf.2 _ _ h'.le _ hF)
    _ = K^(u-j) * (R*w F) := by ring
    _ ≤ K^(u-j) * (A^2 * P * M) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ K^(u-j) * (A^2 * P * (C * (2*a)^(u-j))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hg.2 _ _ h'.le).2 (by positivity)) (by positivity)
    _ = (A^2*C) * ((2*a*K)^(u-j) * P) := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh
      (show 0 ≤ (2*a*K)^(u-j)*P by positivity)).trans_eq (by rw [mul_pow (A^2*C)]; exact (mul_assoc _ _ _).symm)

lemma epj_select (hw : epgRegular D w A) (h : i ≤ j) (h' : j ≤ u)
    {B : ℝ} (hb : 0 < B) (hs : 1 ≤ B * epqSuccess D w G j u t) :
    ∃ F ∈ epqHits D G j u t, epqSuccess D w H i j (t - epWeight F) ≤
      A^2 * B * epqSuccess D w H i u t := by
  have hn : (epqHits D G j u t).Nonempty := by
    by_contra! h
    norm_num [epqSuccess,h] at hs
  obtain ⟨F,hF,hF'⟩ := exists_min_image _ (fun U => epqSuccess D w H i j (t - epWeight U)) hn
  let R := epqSuccess D w H i j (t - epWeight F)
  have hr : 0 ≤ R := epj_success_nn hw _ _ _ _
  have he : R * epqSuccess D w G j u t ≤ A^2 * epqSuccess D w H i u t :=
    epj_success_min hw h h' (filter_subset _ _) hr hF'
  exact ⟨F,hF,(le_mul_of_one_le_right hr hs).trans
    ((show R * (B * epqSuccess D w G j u t) = B * (R * epqSuccess D w G j u t) by ring).le.trans
    ((mul_le_mul_of_nonneg_left he hb.le).trans_eq (by ring)))⟩

theorem epj_control (hw : epgRegular D w A) (hf : epkFloor D w K)
    (hg : epqGrowth D w a C) (ha : 1 < a) : ∃ K : ℝ, epjControl D w K := by
  let Z := A^2*C*(2*a*K)
  let R := max Z (A^2)
  have hA : 1 ≤ A^2 := one_le_pow₀ hw.one
  have hZ : 0 < Z := by
    have := hw.Apos
    have := zero_lt_one.trans_le hg.1
    have := zero_lt_one.trans_le hf.1
    unfold Z
    positivity
  refine ⟨R,hA.trans (le_max_right _ _),epj_success_nn hw,?_,?_,?_⟩
  · intro i H t ht
    have he : epqHits D H i i t = {∅} := by
      ext E
      rw [mem_singleton,epj_hits]
      constructor
      · intro hh
        simpa [epqShell] using hh.1
      · rintro rfl
        exact ⟨empty_subset _,by simpa [epWeight] using ht⟩
    simp [epqSuccess,he,epqTotalMass,epqMass,epqShell,(hw.pos ∅).ne']
  · intro i j u H h h' t F hF
    exact (epj_force hw hf hg ha h h' t hF).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hZ.le (le_max_left _ _) _) (epj_success_nn hw _ _ _ _))
  · intro i j u H G h h' t B hb hs
    obtain ⟨F,hF,hF'⟩ := epj_select (H:=H) hw h h' hb hs
    exact ⟨F,hF,hF'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hb.le) (epj_success_nn hw _ _ _ _))⟩

end EPJControl

section EPJTree
open Finset Filter

abbrev epjWord := Finset ℕ × Finset epLabel
abbrev epjTest := ℕ → ℤ → Prop

def epjTop (D : Finset ℕ) (E : Finset epLabel) (j : ℕ) := E \ epgCut D j

def epjPrior (C F : Finset ℕ) (j : ℕ) := ∀ n > j, n ∈ C ↔ n ∈ F

def epjDifferent (D : Finset ℕ) (E F : Finset epLabel) (j : ℕ) :=
  ∃ b ∈ D.image epwRoot, epwClass (epjTop D E j) b ≠ epwClass (epjTop D F j) b

def epjPair (D : Finset ℕ) (J i : ℕ) (X Y : epjWord) :=
  ∀ j ≥ i, epjPrior X.1 Y.1 j →
    epjTop D X.2 j = epjTop D Y.2 j ∧
    (j ∈ X.1 → j ∉ Y.1 → ∀ z ≥ i, z+J ≤ j → epjDifferent D X.2 Y.2 z)

def epjPath (D : Finset ℕ) (H i u : ℕ) (p : epjTest) (t : ℤ) (X : epjWord) :=
  X.1 ⊆ Ioc i u ∧ X.2 ∈ epqHits D H i u t ∧
  ∀ j ∈ X.1, p j (t - epWeight (epjTop D X.2 j))

structure epjTree (D : Finset ℕ) (H J i u : ℕ) (p : epjTest) (t : ℤ)
    (S : Finset epjWord) : Prop where
  path : ∀ X ∈ S, epjPath D H i u p t X
  pair : ∀ X ∈ S, ∀ Y ∈ S, epjPair D J i X Y

def epjAdd (B : Finset ℕ) (V : Finset epLabel) (X : epjWord) : epjWord :=
  (B ∪ X.1, V ∪ X.2)

variable {D : Finset ℕ} {i j u H J : ℕ} {p : epjTest} {t : ℤ}
  {S T : Finset epjWord} {X Y : epjWord} {V W E : Finset epLabel} {B : Finset ℕ}

lemma epjTree.single (h : V ∈ epqHits D H i u t) :
    epjTree D H J i u p t {(∅,V)} := by
  constructor
  · intro X hX
    obtain rfl := mem_singleton.mp hX
    exact ⟨empty_subset _,h,by simp⟩
  · intro X hX Y hY
    obtain rfl := mem_singleton.mp hX
    obtain rfl := mem_singleton.mp hY
    exact fun _ _ _ => ⟨rfl,fun _ hn => (hn (by assumption)).elim⟩

lemma epj_top_high (h : j ≤ u) (he : E ⊆ epgCut D j) (V : Finset epLabel) :
    epjTop D (V ∪ E) u = epjTop D V u := by
  have he' := he.trans (epg_cut_mono _ h)
  apply Finset.ext
  intro a
  constructor
  · intro hm
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hm
    exact mem_sdiff.mpr ⟨(mem_union.mp hl).resolve_right (mt (fun h => he' h) hr),hr⟩
  · intro hm
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hm
    exact mem_sdiff.mpr ⟨mem_union_left _ hl,hr⟩

lemma epj_top_low {z : ℕ} (h : z ≤ j) (hv : V ⊆ epqShell D j u) (E : Finset epLabel) :
    epjTop D (V ∪ E) z = V ∪ epjTop D E z := by
  apply Finset.ext
  intro a
  constructor
  · intro hm
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hm
    exact mem_union.mpr ((mem_union.mp hl).imp_right fun hh => mem_sdiff.mpr ⟨hh,hr⟩)
  · intro hm
    rcases mem_union.mp hm with ha|ha
    · exact mem_sdiff.mpr ⟨mem_union_left _ ha,
        fun hh => (mem_sdiff.mp (hv ha)).2 (epg_cut_mono D h hh)⟩
    obtain ⟨hl,hr⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_union_right _ hl,hr⟩

lemma epj_top_zero (h : E ⊆ epgCut D u) : epjTop D E u = ∅ :=
  sdiff_eq_empty_iff_subset.mpr h

lemma epj_path_add (hi : i ≤ j) (hu : j < u) (hB : B ⊆ {u}) (hp : u ∈ B → p u t)
    (hv : V ⊆ epqShell D j u) (hx : epjPath D H i j p (t - epWeight V) X) :
    epjPath D H i u p t (epjAdd B V X) := by
  obtain ⟨hc,he,hp'⟩ := hx
  obtain ⟨he,hr⟩ := epj_hits.mp he
  obtain ⟨h₁,h₂,h₃⟩ := epj_concat hi hu.le he hv
  have he' := he.trans sdiff_subset
  refine ⟨union_subset ?_ (hc.trans (Ioc_subset_Ioc le_rfl hu.le)),epj_hits.mpr ⟨?_,?_⟩,?_⟩
  · intro n hn
    rw [mem_singleton.mp (hB hn)]
    exact mem_Ioc.mpr ⟨by omega,le_rfl⟩
  · change V ∪ X.2 ⊆ _
    rw [union_comm]
    exact h₁
  · change epkInterior _ _ _ (t - epWeight (V ∪ X.2))
    rw [epb_weight_union h₃.symm,Nat.cast_add,← sub_sub]
    exact hr
  · intro n hn
    change p n (t - epWeight (epjTop D (V ∪ X.2) n))
    rcases mem_union.mp hn with hn|hn
    · obtain rfl := mem_singleton.mp (hB hn)
      rw [epj_top_zero (union_subset (hv.trans sdiff_subset) (he'.trans (epg_cut_mono D hu.le)))]
      simpa [epWeight] using hp hn
    · have hnj := (mem_Ioc.mp (hc hn)).2
      have hh : Disjoint V (epjTop D X.2 n) :=
        h₂.mono_right (sdiff_subset.trans he')
      rw [epj_top_low hnj hv,epb_weight_union hh,Nat.cast_add,← sub_sub]
      exact hp' n hn

lemma epj_pair_add (hju : j < u) (hB : B ⊆ {u}) (hv : V ⊆ epqShell D j u)
    (hx : epjPath D H i j p t X) (hy : epjPath D H i j p t Y) (h : epjPair D J i X Y) :
    epjPair D J i (epjAdd B V X) (epjAdd B V Y) := by
  have hx' := ((epj_hits.mp hx.2.1).1).trans sdiff_subset
  have hy' := ((epj_hits.mp hy.2.1).1).trans sdiff_subset
  have he (n : ℕ) (hn : n ≤ j) (hu : j < u) : n ∉ B := fun h =>
    (by have := mem_singleton.mp (hB h); omega)
  intro n hn hprior
  change epjTop D (V ∪ X.2) n = epjTop D (V ∪ Y.2) n ∧ _
  have hu := hju
  · have hh : epjPrior X.1 Y.1 n := by
      intro k hk
      by_cases hkj : k ≤ j
      · simpa only [epjAdd,mem_union,he k hkj hu,false_or] using hprior k hk
      · have h₁ : k ∉ X.1 := fun h => hkj (mem_Ioc.mp (hx.1 h)).2
        have h₂ : k ∉ Y.1 := fun h => hkj (mem_Ioc.mp (hy.1 h)).2
        exact iff_of_false h₁ h₂
    obtain ⟨h₁,h₂⟩ := h n hn hh
    constructor
    · rcases le_total j n with h|h
      · rw [epj_top_high h hx',epj_top_high h hy']
      rw [epj_top_low h hv,epj_top_low h hv,h₁]
    intro hnX hnY z hz hz'
    have hnx := (mem_union.mp hnX).resolve_left (fun h => hnY (mem_union_left _ h))
    obtain ⟨b,hb,hb'⟩ := h₂ hnx (fun h => hnY (mem_union_right _ h)) z hz hz'
    have hzj := (show z ≤ n by omega).trans (mem_Ioc.mp (hx.1 hnx)).2
    have hhV : Disjoint V (epgCut D j) :=
      disjoint_left.mpr fun _ h => (mem_sdiff.mp (hv h)).2
    refine ⟨b,hb,?_⟩
    change epwClass (epjTop D (V ∪ X.2) z) b ≠ epwClass (epjTop D (V ∪ Y.2) z) b
    rw [epj_top_low hzj hv,epj_top_low hzj hv,
        epb_class_union (F:=epjTop D X.2 z) (hhV.mono_right (sdiff_subset.trans hx')),
        epb_class_union (F:=epjTop D Y.2 z) (hhV.mono_right (sdiff_subset.trans hy'))]
    exact fun he => hb' (Nat.add_left_cancel he)

end EPJTree

section EPJAdd
open Finset

variable {D : Finset ℕ} {i j u H J : ℕ} {p : epjTest} {t : ℤ}
  {S T : Finset epjWord} {X Y : epjWord} {V W E : Finset epLabel} {B : Finset ℕ}

lemma epjTree.add (hi : i ≤ j) (hu : j < u) (hB : B ⊆ {u}) (hp : u ∈ B → p u t)
    (hv : V ⊆ epqShell D j u) (hs : epjTree D H J i j p (t - epWeight V) S) :
    epjTree D H J i u p t (S.image (epjAdd B V)) := by
  constructor
  · intro X hX
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    exact epj_path_add hi hu hB hp hv (hs.path x hx)
  · intro X hX Y hY
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    exact epj_pair_add hu hB hv (hs.path x hx) (hs.path y hy) (hs.pair x hx y hy)

lemma epjTree.add_card (hu : j < u) (hB : B ⊆ {u})
    (hv : V ⊆ epqShell D j u) (hs : epjTree D H J i j p t S) :
    (S.image (epjAdd B V)).card = S.card := by
  have hb : Disjoint B (Ioc i j) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    have := (mem_Ioc.mp hk').2
    have := mem_singleton.mp (hB hk)
    omega
  have hd : Disjoint V (epgCut D j) := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hv h)).2
  have he (X : epjWord) (hx : X ∈ S) :
      ((epjAdd B V X).1 ∩ Ioc i j,(epjAdd B V X).2 ∩ epgCut D j) = X := by
    apply Prod.ext
    · change (B ∪ X.1) ∩ Ioc i j = X.1
      rw [union_comm,union_inter_distrib_right,inter_eq_left.mpr (hs.path _ hx).1,
        disjoint_iff_inter_eq_empty.mp hb,union_empty]
    · change (V ∪ X.2) ∩ epgCut D j = X.2
      rw [union_comm,epg_inter_eq (((epj_hits.mp (hs.path _ hx).2.1).1).trans sdiff_subset) hd]
  apply card_image_of_injOn
  intro X hx Y hy h
  exact (he X hx).symm.trans (h.symm ▸ he Y hy)

lemma epj_code_end (hu : j < u) (h : epjPath D H i j p t X) :
    u ∉ (epjAdd ∅ V X).1 := by
  intro h'
  have := (mem_Ioc.mp (h.1 ((mem_union.mp h').resolve_left (notMem_empty _)))).2
  omega

lemma epj_split_first (hu : j < u) (hJ : u ≤ j+J) (hv : V ⊆ epqShell D j u)
    (hw : W ⊆ epqShell D j u) (ha : epbApart D 0 (2^j) V W)
    (hx : epjPath D H i j p (t - epWeight V) X) (hy : epjPath D H i j p (t - epWeight W) Y) :
    epjPair D J i (epjAdd {u} V X) (epjAdd ∅ W Y) ∧
    epjPair D J i (epjAdd ∅ W Y) (epjAdd {u} V X) := by
  have h₁ : u ∈ (epjAdd {u} V X).1 := mem_union_left _ (mem_singleton_self _)
  have h₂ : u ∉ (epjAdd ∅ W Y).1 := epj_code_end hu hy
  have hx' := ((epj_hits.mp hx.2.1).1).trans sdiff_subset
  have hy' := ((epj_hits.mp hy.2.1).1).trans sdiff_subset
  have he (n : ℕ) (hn : u ≤ n) :
      epjTop D (V ∪ X.2) n = epjTop D (W ∪ Y.2) n := by
    have h₁ := epg_cut_mono D hn
    have h₂ := epg_cut_mono D (hu.le.trans hn)
    exact (epj_top_zero (union_subset (hv.trans (sdiff_subset.trans h₁)) (hx'.trans h₂))).trans
      (epj_top_zero (union_subset (hw.trans (sdiff_subset.trans h₁)) (hy'.trans h₂))).symm
  constructor
  · intro n _ hn
    have hlo := le_of_not_gt fun h => h₂ ((hn _ h).mp h₁)
    refine ⟨he _ hlo,fun hnX _ z _ hz => ?_⟩
    have hnu : n ≤ u := by
      rcases mem_union.mp hnX with h|h
      · exact (mem_singleton.mp h).le
      · exact (mem_Ioc.mp (hx.1 h)).2.trans hu.le
    have hzj : z ≤ j := by omega
    obtain ⟨b,hb,hb'⟩ := ha
    refine ⟨b,hb,?_⟩
    change epwClass (epjTop D (V ∪ X.2) z) b ≠ epwClass (epjTop D (W ∪ Y.2) z) b
    rw [epj_top_low hzj hv,epj_top_low hzj hw]
    exact hb' _ (sdiff_subset.trans hx') _ (sdiff_subset.trans hy')
  · intro n _ hn
    have hlo := le_of_not_gt fun h => h₂ ((hn _ h).mpr h₁)
    refine ⟨(he _ hlo).symm,fun hnY _ => ?_⟩
    have := (mem_Ioc.mp (hy.1 ((mem_union.mp hnY).resolve_left (notMem_empty _)))).2
    omega

lemma epjTree.split (hi : i ≤ j) (hu : j < u) (hJ : u ≤ j+J)
    (hp : p u t) (hv : V ⊆ epqShell D j u) (hw : W ⊆ epqShell D j u)
    (ha : epbApart D 0 (2^j) V W)
    (hs : epjTree D H J i j p (t - epWeight V) S) (ht : epjTree D H J i j p (t - epWeight W) T) :
    ∃ U, epjTree D H J i u p t U ∧ U.card = S.card + T.card := by
  let L := S.image (epjAdd {u} V)
  let R := T.image (epjAdd ∅ W)
  have hl := epjTree.add hi hu (Subset.refl _) (fun _ => hp) hv hs
  have hr := epjTree.add hi hu (empty_subset _) (fun h => (notMem_empty _ h).elim) hw ht
  have hpair (X : epjWord) (hx : X ∈ L) (Y : epjWord) (hy : Y ∈ R) :
      epjPair D J i X Y ∧ epjPair D J i Y X := by
    obtain ⟨x,hxS,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hyT,rfl⟩ := mem_image.mp hy
    exact epj_split_first hu hJ hv hw ha (hs.path _ hxS) (ht.path _ hyT)
  refine ⟨L ∪ R,⟨?_,?_⟩,?_⟩
  · intro X hx
    exact (mem_union.mp hx).elim (hl.path _) (hr.path _)
  · intro X hx Y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hl.pair X hx Y hy
    · exact (hpair X hx Y hy).1
    · exact (hpair Y hy X hx).2
    · exact hr.pair X hx Y hy
  have hd : Disjoint L R := by
    refine disjoint_left.mpr fun X hx hy => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hy
    have hh : u ∉ (epjAdd ∅ W y).1 := epj_code_end hu (ht.path _ hy)
    rw [he] at hh
    exact hh (mem_union_left _ (mem_singleton_self _))
  rw [card_union_of_disjoint hd]
  exact congrArg₂ (· + ·) (epjTree.add_card hu (Subset.refl _) hv hs)
    (epjTree.add_card hu (empty_subset _) hw ht)

end EPJAdd

section EPJBudget
open Finset

def epjBudget (D : Finset ℕ) (w : epgWeight) (H J i : ℕ) (p : epjTest)
    (d : ℕ → ℕ) (K c : ℝ) (α u : ℕ) (t : ℤ) :=
  ∃ S : Finset epjWord, epjTree D H J i u p t S ∧
    1 ≤ c^(u-i) * K^(d u) * (S.card:ℝ)^α * epqSuccess D w H i u t

variable {D : Finset ℕ} {w : epgWeight} {i j u H J α : ℕ} {p : epjTest} {t : ℤ}
  {V W : Finset epLabel} {c K R : ℝ} {d : ℕ → ℕ}

lemma epj_budget_calc (hc : 1 ≤ c) (hk : 1 ≤ K) (hi : i ≤ j) (hu : j ≤ u)
    {P Q : ℝ} {s s' : ℕ} (hq : 0 ≤ Q) (h : 1 ≤ c^(j-i)*K^(d j)*(s:ℝ)^α*P)
    (h' : P ≤ R * Q) (hr : K^(d j)*R*(s:ℝ)^α ≤ c^(u-j)*K^(d u)*(s':ℝ)^α) :
    1 ≤ c^(u-i)*K^(d u)*(s':ℝ)^α*Q := by
  have := zero_lt_one.trans_le hc
  have := zero_lt_one.trans_le hk
  calc
    1 ≤ c^(j-i)*K^(d j)*(s:ℝ)^α*(R * Q) := h.trans (mul_le_mul_of_nonneg_left h' (by positivity))
    _ = c^(j-i)*(K^(d j)*R*(s:ℝ)^α)*Q := by ring
    _ ≤ c^(j-i)*(c^(u-j)*K^(d u)*(s':ℝ)^α)*Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) hq
    _ = _ := by rw [show u-i = j-i+(u-j) by omega,pow_add]; ring

lemma epjBudget.end_at (hk : epjControl D w K) (hc : 1 ≤ c) (hi : i ≤ u)
    (hd : u-i ≤ d u) (hv : V ∈ epqHits D H i u t) :
    epjBudget D w H J i p d K c α u t := by
  have he := hk.force (H:=H) (le_refl i) hi t V (epj_hits.mp hv).1
  rw [hk.stop (epj_hits.mp hv).2] at he
  refine ⟨_,epjTree.single hv,?_⟩
  rw [card_singleton,Nat.cast_one,one_pow,mul_one]
  exact he.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ hk.one hd).trans
      (le_mul_of_one_le_left (by have := hk.one; positivity)
        (one_le_pow₀ hc))) (hk.nn _ _ _ _))

lemma epjBudget.extend (hk : epjControl D w K) (hc : 1 ≤ c) (hi : i ≤ j) (hu : j < u)
    (hv : V ⊆ epqShell D j u)
    (h' : epqSuccess D w H i j (t - epWeight V) ≤ R * epqSuccess D w H i u t)
    (hr : K^(d j)*R ≤ c^(u-j)*K^(d u))
    (h : epjBudget D w H J i p d K c α j (t - epWeight V)) :
    epjBudget D w H J i p d K c α u t := by
  obtain ⟨S,hs,hh⟩ := h
  refine ⟨_,epjTree.add hi hu (empty_subset _) (fun h => (notMem_empty _ h).elim) hv hs,?_⟩
  rw [epjTree.add_card hu (empty_subset _) hv hs]
  exact epj_budget_calc hc hk.one hi hu.le (hk.nn _ _ _ _) hh h'
    (mul_le_mul_of_nonneg_right hr (by positivity))

lemma epj_short_price (hk : 1 ≤ K) (hc : 1 ≤ c) (hJ : u ≤ j+J) (hd : d j ≤ d u)
    (hα : K^J ≤ (2:ℝ)^α) {s b : ℕ} (hs : 2*s ≤ b) :
    K^(d j)*K^(u-j)*(s:ℝ)^α ≤ c^(u-j)*K^(d u)*(b:ℝ)^α := by
  have := zero_lt_one.trans_le hc
  have := zero_lt_one.trans_le hk
  have hh : (2:ℝ)*s ≤ b := by exact_mod_cast hs
  calc
    _ ≤ K^(d u)* (2:ℝ)^α * (s:ℝ)^α := by
      have hh₁ := (pow_le_pow_right₀ hk (show u-j ≤ J by omega)).trans hα
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hk hd) hh₁
        (by positivity) (by positivity)) (by positivity)
    _ = K^(d u) * (2*(s:ℝ))^α := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc))
      (pow_le_pow_left₀ (by positivity) hh α) (by positivity) (by positivity)

lemma epjBudget.branch (hk : epjControl D w K) (hc : 1 ≤ c) (hi : i ≤ j) (hu : j < u)
    (hJ : u ≤ j+J) (hd : d j ≤ d u) (hα : K^J ≤ (2:ℝ)^α)
    (hp : p u t) (hv : V ⊆ epqShell D j u) (hw : W ⊆ epqShell D j u)
    (ha : epbApart D 0 (2^j) V W)
    (h₁ : epjBudget D w H J i p d K c α j (t - epWeight V))
    (h₂ : epjBudget D w H J i p d K c α j (t - epWeight W)) :
    epjBudget D w H J i p d K c α u t := by
  obtain ⟨S,hs,hh⟩ := h₁
  obtain ⟨T,ht,hh'⟩ := h₂
  obtain ⟨U,hU,hU'⟩ := epjTree.split hi hu hJ hp hv hw ha hs ht
  refine ⟨U,hU,?_⟩
  rcases le_total S.card T.card with h|h
  · exact epj_budget_calc hc hk.one hi hu.le (hk.nn _ _ _ _) hh
      (hk.force hi hu.le t V hv) (epj_short_price hk.one hc hJ hd hα (by omega))
  · exact epj_budget_calc hc hk.one hi hu.le (hk.nn _ _ _ _) hh'
      (hk.force hi hu.le t W hw) (epj_short_price hk.one hc hJ hd hα (by omega))

end EPJBudget

section EPJDebt
open Finset Filter

noncomputable def epjDebt (D : Finset ℕ) (G L T i u : ℕ) :=
  T + 2*(eaSet (Ico i u) (epjGap (epjMark D G) L)).card

variable {D : Finset ℕ} {G L T i u j J : ℕ}

lemma epj_debt_mono (h : j ≤ u) : epjDebt D G L T i j ≤ epjDebt D G L T i u := by
  have hh (p : ℕ → Prop) : eaSet (Ico i j) p ⊆ eaSet (Ico i u) p := fun _ hx =>
    ea_mem.mpr ⟨Ico_subset_Ico le_rfl h (ea_mem.mp hx).1,(ea_mem.mp hx).2⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (card_le_card (hh _))) _

lemma epj_debt (hJ : 2*(G+L+6) ≤ J) (hu : j+J < u)
    (hh : ∀ n > j, n+G+5 ≤ u → ¬epjMark D G n) :
    epjDebt D G L T i j + (u-j) ≤ epjDebt D G L T i u ∨ j < i := by
  by_cases hi : j < i
  · exact Or.inr hi
  left
  let p := epjGap (epjMark D G) L
  let V := Ico (j+1) (u-(G+L+5))
  have hs : eaSet (Ico i j) p ∪ V ⊆ eaSet (Ico i u) p := by
    intro t ht
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨ht,hp⟩ := ea_mem.mp ht
      exact ea_mem.mpr ⟨Ico_subset_Ico le_rfl (by omega : j ≤ u) ht,hp⟩
    · obtain ⟨hl,hr⟩ := mem_Ico.mp ht
      refine ea_mem.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun n hn => ?_⟩
      obtain ⟨hl',hr'⟩ := mem_Ico.mp hn
      exact hh n (by omega) (by omega)
  have hd : Disjoint (eaSet (Ico i j) p) V := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    have := (mem_Ico.mp (ea_mem.mp ht).1).2
    have := (mem_Ico.mp ht').1
    omega
  have he := card_le_card hs
  rw [card_union_of_disjoint hd] at he
  unfold V at he
  rw [Nat.card_Ico] at he
  unfold p at he
  unfold epjDebt
  omega

lemma epj_next (D : Finset ℕ) (G i u : ℕ) :
    (∀ n > i, n+G+5 ≤ u → ¬epjMark D G n) ∨
    ∃ j > i, j+G+5 ≤ u ∧ epjMark D G j ∧
       ∀ n > j, n+G+5 ≤ u → ¬epjMark D G n := by
  let V := eaSet (Ioc i u) (fun n => n+G+5 ≤ u ∧ epjMark D G n)
  by_cases h : V.Nonempty
  · let j := V.max' h
    obtain ⟨hj,hj',hh⟩ := ea_mem.mp (V.max'_mem h)
    refine Or.inr ⟨j,(mem_Ioc.mp hj).1,hj',hh,fun n hn hn' he => ?_⟩
    exact hn.not_ge (le_max' _ _ (ea_mem.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1.trans hn,by omega⟩,hn',he⟩))
  exact Or.inl fun n hn hn' he => h ⟨n,ea_mem.mpr ⟨mem_Ioc.mpr ⟨hn,by omega⟩,hn',he⟩⟩

lemma epj_debt_end (hJ : 2*(G+L+6) ≤ J) (ht : J ≤ T)
    (hh : ∀ n > i, n+G+5 ≤ u → ¬epjMark D G n) : u-i ≤ epjDebt D G L T i u := by
  rcases le_or_gt u (i+J) with h|h
  · unfold epjDebt; omega
  · have := (epj_debt (T:=T) (i:=i) hJ h hh).resolve_right (lt_irrefl _)
    omega

end EPJDebt

section EPJRun
open Finset Filter

def epjPoor (D : Finset ℕ) (w : epgWeight) (G : ℕ) (q : ℝ) (m M u : ℕ) (t : ℤ) :=
  ∀ n : ℕ, m ≤ n → n ≤ M → (2*q)^n * epqSuccess D w G (u-n) u t < 1

variable {D : Finset ℕ} {w : epgWeight} {i j u G L J α m M : ℕ} {t : ℤ}
  {c q K : ℝ} {d : ℕ → ℕ}

lemma epj_terminal (hd : ∀ d ∈ D, 3 ≤ d) (ho : epkOk D G i) (hi : i ≤ u)
    (ht : epkInterior D G u t) : (epqHits D G i u t).Nonempty := by
  have hh : epkTrim G i ≤ epkTrim G u :=
    Nat.div_le_div_right (Nat.pow_le_pow_right (by decide) hi)
  have he : epkCentral (epgCut D u) (epkTrim G i) t := by
    obtain ⟨hl,hu⟩ := ht
    exact ⟨by omega,by omega⟩
  obtain ⟨V,hV,hV'⟩ := epk_landing hd hi ho he
  exact ⟨V,epj_hits.mpr ⟨hV,hV'⟩⟩

lemma epj_run (hd : ∀ d ∈ D, 3 ≤ d) (hk : epjControl D w K) (hc : 1 ≤ c) (hq : 1 < q)
    (hm : 1 ≤ m) (hm' : ∀ n ≥ m, K * (2*q)^n ≤ c^n)
    (hJ : 2*(G+L+6) ≤ J) (hα : K^J ≤ (2:ℝ)^α) (ho : epkOk D G i)
    (hi : i ≤ u) (ht : epkInterior D G u t) :
    epjBudget D w G J i (epjPoor D w G q m M) (epjDebt D G L (M+J) i) K c α u t := by
  induction u using Nat.strong_induction_on generalizing t with
  | ind u ih =>
    let e := epjDebt D G L (M+J) i
    let p := epjPoor D w G q m M
    have hend (h : u-i ≤ e u) : epjBudget D w G J i p e K c α u t := by
      obtain ⟨V,hV⟩ := epj_terminal hd ho hi ht
      exact epjBudget.end_at hk hc hi h hV
    by_cases h : u-i ≤ M
    · exact hend (by unfold e epjDebt; omega)
    have hK := hk.one
    by_cases hp : p u t
    · rcases epj_next D G i u with hnone | ⟨j,hj,hj',hj'',hnext⟩
      · exact hend (epj_debt_end hJ (by omega) hnone)
      obtain ⟨V,hV,W,hW,ha⟩ := hj'' u hj' t ht
      obtain ⟨hv,hv'⟩ := epj_hits.mp hV
      obtain ⟨hw,hw'⟩ := epj_hits.mp hW
      have hju : j < u := by omega
      have hh := ih j hju hj.le hv'
      rcases le_or_gt u (j+J) with hshort|hlong
      · exact epjBudget.branch hk hc hj.le hju hshort (epj_debt_mono hju.le) hα hp hv hw ha hh
          (ih j hju hj.le hw')
      refine epjBudget.extend hk hc hj.le hju hv (hk.force hj.le hju.le t V hv) ?_ hh
      have hprice : e j + (u-j) ≤ e u := (epj_debt hJ hlong hnext).resolve_right (by omega)
      rw [← pow_add]
      exact (pow_le_pow_right₀ hK hprice).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc))
    unfold p epjPoor at hp
    push Not at hp
    obtain ⟨n,hn,hn',hs⟩ := hp
    have h₁ : i ≤ u-n := by omega
    have h₂ : u-n < u := by omega
    obtain ⟨V,hV,hV'⟩ := hk.select (H:=G) h₁ h₂.le (by positivity) hs
    obtain ⟨hv,hv'⟩ := epj_hits.mp hV
    refine epjBudget.extend hk hc h₁ h₂ hv hV' ?_ (ih _ h₂ h₁ hv')
    rw [show u-(u-n) = n by omega,mul_comm (K ^ _)]
    exact mul_le_mul (hm' n hn) (pow_le_pow_right₀ hK (epj_debt_mono h₂.le))
      (by positivity) (by positivity)

end EPJRun

section EPJGain
open Finset Filter

def epjRich (D : Finset ℕ) (H J s : ℕ) (p : epjTest) (n i : ℕ) :=
  ∃ (t : ℤ) (S : Finset epjWord), epjTree D H J i (i+n) p t S ∧ 2^n ≤ S.card^s

def epjAvoid (D : Finset ℕ) (w : epgWeight) :=
  ∀ G : ℕ, 3 ≤ G → ∀ q : ℝ, 1 < q → ∀ m J s r : ℕ, 1 ≤ m → 1 ≤ J → 1 ≤ s → 1 ≤ r →
    ∃ M : ℕ, ∀ᶠ n in atTop, epjFew (epjRich D G J s (epjPoor D w G q m M) n) r

variable {D : Finset ℕ} {w : epgWeight} {i u G L J α m M n s R T : ℕ} {t : ℤ}
  {c q K b P : ℝ}

lemma epj_gain (hc : 1 ≤ c) (hb : 1 < b) (hK : 1 ≤ K) (hr : K ≤ b^R)
    (ht : 2 ≤ b^T) {d : ℕ} (hd : 2*(R*d) ≤ n) (hp : 0 ≤ P)
    (h₁ : 1 ≤ c^n*K^d*(s:ℝ)^α*P) (h₂ : (c*b)^n*P < 1) : 2^n ≤ s^(α*2*T) := by
  have hc' := zero_lt_one.trans_le hc
  have hb' := zero_lt_one.trans hb
  have hK' := zero_lt_one.trans_le hK
  have hh : b^n ≤ b^(R*d) * (s:ℝ)^α := by
    by_contra! h
    apply h₂.not_ge
    apply h₁.trans
    refine mul_le_mul_of_nonneg_right ?_ hp
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hK'.le hr d).trans_eq (pow_mul _ _ _).symm)
        (by positivity)).trans h.le) (by positivity)
  have he : b^n ≤ (s:ℝ)^(α*2) := by
    apply le_of_mul_le_mul_left _ (pow_pos hb' n)
    calc
      b^n*b^n = (b^n)^2 := (sq _).symm
      _ ≤ (b^(R*d)*(s:ℝ)^α)^2 := pow_le_pow_left₀ (by positivity) hh _
      _ ≤ _ := by
        rw [mul_pow,← pow_mul,← pow_mul,mul_comm (R*d)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le hd) (by positivity)
  have h₃ : (2:ℝ)^n ≤ (s:ℝ)^(α*2*T) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) ht n).trans
      ((show (b^T)^n = (b^n)^T by rw [← pow_mul,← pow_mul,mul_comm]).le.trans
        (pow_le_pow_left₀ (by positivity) he _))
  exact_mod_cast h₃

lemma epj_small_debt (h₁ : 4*R*(M+J) ≤ n)
    (h₂ : 8*R*epjVisits (epjGap (epjMark D G) L) n i ≤ n) :
    2*(R*epjDebt D G L (M+J) i (i+n)) ≤ n := by
  change 2*(R*(M+J+2*epjVisits (epjGap (epjMark D G) L) n i)) ≤ n
  linarith only [h₁,h₂]

lemma epj_bad_rich (hd : ∀ d ∈ D, 3 ≤ d) (hk : epjControl D w K) (hc : 1 ≤ c) (hq : 1 < q)
    (hm : 1 ≤ m) (hm' : ∀ n ≥ m, K * (2*q)^n ≤ c^n)
    (hJ : 2*(G+L+6) ≤ J) (hα : K^J ≤ (2:ℝ)^α)
    (hb : 1 < b) (hr : K ≤ b^R) (ht : 2 ≤ b^T)
    (h₁ : 4*R*(M+J) ≤ n) (ho : epkOk D G i)
    (h₂ : 8*R*epjVisits (epjGap (epjMark D G) L) n i ≤ n)
    (h₃ : ¬epqStep D w (c*b/2) G G n (i+n)) :
    epjRich D G J (α*2*T) (epjPoor D w G q m M) n i := by
  unfold epqStep at h₃
  simp only [Nat.le_add_left,true_and,Nat.add_sub_cancel] at h₃
  push Not at h₃
  obtain ⟨t,ht',ht''⟩ := h₃
  obtain ⟨S,hS,hS'⟩ := epj_run hd hk hc hq hm hm' hJ hα ho (Nat.le_add_right i n) ht'
  rw [Nat.add_sub_cancel_left] at hS'
  rw [show 2*(c*b/2) = c*b by ring] at ht''
  exact ⟨_,_,hS,epj_gain hc hb hk.one hr ht (epj_small_debt h₁ h₂) (hk.nn _ _ _ _) hS' ht''⟩

end EPJGain

section EPJClose
open Finset Filter
open scoped Pointwise

variable {D : Finset ℕ} {w : epgWeight} {q K : ℝ} {r : ℕ}

lemma epj_tuning (_hk : 1 ≤ K) (hq : 1 < q) :
    ∃ (q' c b : ℝ) (m R T : ℕ), 1 < q' ∧ 1 ≤ c ∧ 1 < b ∧ q = c*b/2 ∧
       1 ≤ m ∧ 1 ≤ R ∧ 1 ≤ T ∧ (∀ n ≥ m, K * (2*q')^n ≤ c^n) ∧ K ≤ b^R ∧ 2 ≤ b^T := by
  obtain ⟨q',hq',h'⟩ := exists_between hq
  obtain ⟨c,hc,hc'⟩ := exists_between (show 2*q' < 2*q by linarith)
  have hc'' : 0 < c := by linarith
  let b := 2*q/c
  have hb : 1 < b := (one_lt_div hc'').mpr hc'
  have he : 1 < c/(2*q') := (one_lt_div (by positivity)).mpr hc
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt K he
  obtain ⟨R,hR⟩ := pow_unbounded_of_one_lt K hb
  obtain ⟨T,hT⟩ := pow_unbounded_of_one_lt 2 hb
  refine ⟨q',c,b,m+1,R+1,T+1,hq',by linarith,hb,by unfold b; field_simp,by omega,by omega,
    by omega,?_,hR.le.trans (pow_le_pow_right₀ hb.le (Nat.le_succ _)),
    hT.le.trans (pow_le_pow_right₀ hb.le (Nat.le_succ _))⟩
  intro n hn
  have hh := hm.le.trans (pow_le_pow_right₀ he.le (show m ≤ n by omega))
  rwa [div_pow,le_div_iff₀ (by positivity)] at hh

lemma epj_unshift {p : ℕ → Prop} {n : ℕ}
    (h : epjFew (fun i => p (i+n)) (2*(2*r))) : epjFew p r := by
  refine (h.back n).eventually ?_
  filter_upwards [eventually_ge_atTop n] with i hi hp
  rwa [Nat.sub_add_cancel hi]

theorem epj_many (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) (hk : epjControl D w K) (ha : epjAvoid D w) : epqMany D w := by
  intro q hq r hr
  obtain ⟨q',c,b,m,R,T,hq',hc,hb,he,hm,hR,hT,hc',hR',hT'⟩ := epj_tuning hk.one hq
  let r' := 2*(2*r)
  have hr' : 1 ≤ r' := by unfold r'; omega
  obtain ⟨G₁,hG₁⟩ := epj_frequent hd hs hg (r:=2*(2*(2*r'))*(8*R))
    (Nat.succ_le_iff.mpr (by positivity))
  obtain ⟨G₂,hG₂⟩ := epj_few_blocked (epk_descent hd hs hg) (by omega : 1 ≤ 2*r')
  refine ⟨G₁+G₂+3,fun G hG N => ?_⟩
  obtain ⟨L,hL,hL'⟩ := hG₁ G (by omega)
  let J := 2*(G+L+6)
  obtain ⟨α,hα⟩ := pow_unbounded_of_one_lt (K^J) (by norm_num : (1:ℝ) < 2)
  have hα' : K^J ≤ (2:ℝ)^(α+1) :=
    hα.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  obtain ⟨M,hM⟩ := ha G (by omega) q' hq' m J ((α+1)*2*T) (2*(2*r')) hm
    (by unfold J; omega) (Nat.succ_le_iff.mpr (by positivity)) (by omega)
  obtain ⟨n,hn,hN,hM',hn'⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (r*(G+1)+N)).and ((eventually_ge_atTop (4*R*(M+J))).and hM))).exists
  have hv : epjFew (fun i => n < 8*R*epjVisits (epjGap (epjMark D G) L) n i) (2*(2*r')) :=
    hL'.average hn (fun i hi => hi.le)
  refine ⟨G,n,by omega,hN,epjFew.good (epj_unshift (n:=n) ?_)⟩
  refine ((hG₂ G (by omega)).union (hv.union hn')).mono (fun i hi => ?_)
  by_cases ho : epkOk D G i
  · right
    rcases lt_or_ge n (8*R*epjVisits (epjGap (epjMark D G) L) n i) with h|h
    · exact Or.inl h
    · rw [he] at hi
      exact Or.inr (epj_bad_rich hd hk hc hq' hm hc' (le_refl J) hα' hb hR' hT' hM' ho h hi)
  exact Or.inl ho

theorem ep_suffices_trees {M : epqBase} {W : epqWeight M}
    (hs : 1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) (hg : M.D.gcd id = 1) (hm : M.valid)
    (ha : epqStrong M.B W.p) (hu : epBUpper M.B W.p) (hl : epjAvoid M.D W.w)
    (hp : epqPositive M.B W.p) (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k := by
  obtain ⟨C,hC⟩ := W.growth
  obtain ⟨K,hK⟩ := epj_control W.regular W.floor hC (W.rate_gt ha)
  exact ep_suffices_product hs hg hm ha hu (epj_many M.min hs hg hK hl) hp k

end EPJClose

section EPLaws
open Finset
open scoped Classical

structure epLaw (Ω : Type*) where
  w : Ω → ℝ
  nn : ∀ i, 0 ≤ w i

variable {Ω A B C D : Type*}

lemma epLaw.ext {p q : epLaw Ω} (h : p.w = q.w) : p = q := by
  cases p
  cases q
  congr

def epJoint (X : Ω → A) (Y : Ω → B) : Ω → A × B := fun i => (X i, Y i)

lemma epJoint_apply (X : Ω → A) (Y : Ω → B) (i : Ω) :
    epJoint X Y i = (X i,Y i) := rfl

noncomputable def epLaw.slice (p : epLaw Ω) (X : Ω → A) (x : A) : epLaw Ω :=
  ⟨fun i => if X i = x then p.w i else 0, fun i => by split <;> simp [p.nn]⟩

noncomputable def epLaw.scale (p : epLaw Ω) (c : ℝ) (hc : 0 ≤ c) : epLaw Ω :=
  ⟨fun i => c * p.w i, fun i => mul_nonneg hc (p.nn i)⟩

noncomputable def epLaw.prod (p : epLaw Ω) (q : epLaw A) : epLaw (Ω × A) :=
  ⟨fun i => p.w i.1 * q.w i.2, fun _ => mul_nonneg (p.nn _) (q.nn _)⟩

def epLaw.Ref (p : epLaw Ω) (X : Ω → A) (Y : Ω → B) : Prop :=
  ∀ i j, 0 < p.w i → 0 < p.w j → X i = X j → Y i = Y j

variable (p : epLaw Ω)

lemma epLaw.slice_w (X : Ω → A) (x : A) (i : Ω) :
    (p.slice X x).w i = if X i = x then p.w i else 0 := rfl

lemma epLaw.slice_pos (X : Ω → A) (x : A) (i : Ω) :
    0 < (p.slice X x).w i ↔ X i = x ∧ 0 < p.w i := by
  by_cases h : X i = x <;> simp [slice_w,h]

lemma epLaw.ref_refl (X : Ω → A) : p.Ref X X := fun _ _ _ _ h => h

lemma epLaw.ref_fst (X : Ω → A) (Y : Ω → B) : p.Ref (epJoint X Y) X :=
  fun _ _ _ _ h => congrArg Prod.fst h

lemma epLaw.ref_snd (X : Ω → A) (Y : Ω → B) : p.Ref (epJoint X Y) Y :=
  fun _ _ _ _ h => congrArg Prod.snd h

lemma epLaw.Ref.trans {p : epLaw Ω} {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (h : p.Ref X Y) (g : p.Ref Y Z) : p.Ref X Z :=
  fun i j hi hj e => g i j hi hj (h i j hi hj e)

lemma epLaw.Ref.pair {p : epLaw Ω} {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (h : p.Ref X Y) (g : p.Ref X Z) : p.Ref X (epJoint Y Z) :=
  fun i j hi hj e => Prod.ext (h i j hi hj e) (g i j hi hj e)

lemma epLaw.Ref.slice {p : epLaw Ω} {X : Ω → A} {Y : Ω → B}
    (h : p.Ref X Y) (Z : Ω → C) (z : C) : (p.slice Z z).Ref X Y := by
  intro i j hi hj
  exact h i j ((p.slice_pos Z z i).mp hi).2 ((p.slice_pos Z z j).mp hj).2

variable [Fintype Ω]

noncomputable def epLaw.E (f : Ω → ℝ) : ℝ := ∑ i, p.w i * f i

noncomputable def epLaw.mass : ℝ := ∑ i, p.w i

noncomputable def epLaw.atom (X : Ω → A) (x : A) : ℝ := (p.slice X x).mass

noncomputable def epLaw.vals (X : Ω → A) : Finset A :=
  (univ.filter (fun i => 0 < p.w i)).image X

noncomputable def epLaw.H (X : Ω → A) : ℝ :=
  p.E (fun i => Real.log p.mass - Real.log (p.atom X (X i)))

noncomputable def epLaw.Hc (X : Ω → A) (Y : Ω → B) : ℝ :=
  p.H (epJoint Y X) - p.H Y

noncomputable def epLaw.I (X : Ω → A) (Y : Ω → B) : ℝ :=
  p.H X - p.Hc X Y

noncomputable def epLaw.Ic (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : ℝ :=
  p.Hc X Z - p.Hc X (epJoint Z Y)

lemma epLaw.mass_slice (X : Ω → A) (x : A) :
    (p.slice X x).mass = p.atom X x := rfl

lemma epLaw.mass_nn : 0 ≤ p.mass := sum_nonneg (fun _ _ => p.nn _)

lemma epLaw.w_le_mass (i : Ω) : p.w i ≤ p.mass :=
  single_le_sum (f:=p.w) (fun _ _ => p.nn _) (mem_univ i)

lemma epLaw.mass_pos {i : Ω} (hi : 0 < p.w i) : 0 < p.mass :=
  hi.trans_le (p.w_le_mass _)

lemma epLaw.atom_nn (X : Ω → A) (x : A) : 0 ≤ p.atom X x :=
  (p.slice X x).mass_nn

lemma epLaw.atom_le_mass (X : Ω → A) (x : A) : p.atom X x ≤ p.mass := by
  unfold atom mass
  apply sum_le_sum
  intro i _
  rw [slice_w]
  split
  · exact le_rfl
  · exact p.nn _

lemma epLaw.w_le_atom (X : Ω → A) (i : Ω) : p.w i ≤ p.atom X (X i) := by
  have h := (p.slice X (X i)).w_le_mass i
  simpa only [slice_w, ite_true, mass_slice] using h

lemma epLaw.atom_pos (X : Ω → A) {i : Ω} (hi : 0 < p.w i) : 0 < p.atom X (X i) :=
  hi.trans_le (p.w_le_atom X i)

lemma epLaw.mem_vals {X : Ω → A} {x : A} :
    x ∈ p.vals X ↔ ∃ i, 0 < p.w i ∧ X i = x := by simp [vals]

lemma epLaw.mem_vals_of_pos (X : Ω → A) {i : Ω} (hi : 0 < p.w i) : X i ∈ p.vals X :=
  p.mem_vals.mpr ⟨i,hi,rfl⟩

lemma epLaw.atom_pos_of_mem {X : Ω → A} {x : A} (h : x ∈ p.vals X) :
    0 < p.atom X x := by
  obtain ⟨i,hi,rfl⟩ := p.mem_vals.mp h
  exact p.atom_pos X hi

lemma epLaw.E_congr {f g : Ω → ℝ}
    (h : ∀ i, 0 < p.w i → f i = g i) : p.E f = p.E g := by
  apply sum_congr rfl
  intro i _
  rcases (p.nn i).eq_or_lt with he|hi
  · rw [← he, zero_mul, zero_mul]
  · rw [h i hi]

lemma epLaw.E_mono {f g : Ω → ℝ}
    (h : ∀ i, 0 < p.w i → f i ≤ g i) : p.E f ≤ p.E g := by
  apply sum_le_sum
  intro i _
  rcases (p.nn i).eq_or_lt with he|hi
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h i hi) hi.le

lemma epLaw.E_const (c : ℝ) : p.E (fun _ => c) = p.mass * c := by
  simp only [E, mass, sum_mul]

lemma epLaw.E_zero : p.E (fun _ => 0) = 0 := by simp [E_const]

lemma epLaw.E_add (f g : Ω → ℝ) :
    p.E (fun i => f i + g i) = p.E f + p.E g := by
  simp only [E, mul_add, sum_add_distrib]

lemma epLaw.E_sub (f g : Ω → ℝ) :
    p.E (fun i => f i - g i) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma epLaw.E_mul (f : Ω → ℝ) (c : ℝ) :
    p.E (fun i => f i * c) = p.E f * c := by
  simp only [E, sum_mul, mul_assoc]

lemma epLaw.mul_E (c : ℝ) (f : Ω → ℝ) :
    p.E (fun i => c * f i) = c * p.E f := by
  simpa only [mul_comm c] using p.E_mul f c

lemma epLaw.E_sum (s : Finset A) (f : A → Ω → ℝ) :
    p.E (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, p.E (f a) := by
  simp only [E, mul_sum]
  exact sum_comm

lemma epLaw.sum_slice_E (X : Ω → A) (f : Ω → ℝ) :
    ∑ x ∈ p.vals X, (p.slice X x).E f = p.E f := by
  simp only [E, slice_w, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rcases (p.nn i).eq_or_lt with he|hi
  · simp [← he]
  · simp [p.mem_vals_of_pos X hi]

lemma epLaw.slice_E_eq {X : Ω → A} {x : A} {f : Ω → ℝ} {a : ℝ}
    (h : ∀ i, 0 < p.w i → X i = x → f i = a) : (p.slice X x).E f = p.atom X x * a := by
  rw [← mass_slice, ← E_const]
  apply E_congr
  intro i hi
  rw [slice_pos] at hi
  exact h i hi.2 hi.1

lemma epLaw.E_eq_sum (X : Ω → A) (g : A → ℝ) :
    p.E (fun i => g (X i)) = ∑ x ∈ p.vals X, p.atom X x * g x := by
  rw [← p.sum_slice_E X]
  apply sum_congr rfl
  intro x _
  exact p.slice_E_eq (fun _ _ h => congrArg g h)

lemma epLaw.sum_atom (X : Ω → A) : ∑ x ∈ p.vals X, p.atom X x = p.mass := by
  simpa [E_const] using (p.E_eq_sum X (fun _ => 1)).symm

lemma epLaw.atom_pair (X : Ω → A) (Y : Ω → B) (x : A) (y : B) :
    p.atom (epJoint X Y) (x,y) = (p.slice X x).atom Y y := by
  unfold atom mass
  apply sum_congr rfl
  intro i _
  by_cases h : Y i = y <;> simp [slice_w,epJoint_apply,h]

lemma epLaw.Hc_eq_E (X : Ω → A) (Y : Ω → B) :
    p.Hc X Y = p.E (fun i => Real.log (p.atom Y (Y i)) -
      Real.log (p.atom (epJoint Y X) (Y i,X i))) := by
  unfold Hc H
  rw [← E_sub]
  apply E_congr
  intro i _
  simp only [epJoint_apply]
  ring

lemma epLaw.Hc_eq_sum (X : Ω → A) (Y : Ω → B) :
    p.Hc X Y = ∑ y ∈ p.vals Y, (p.slice Y y).H X := by
  rw [Hc_eq_E, ← p.sum_slice_E Y]
  apply sum_congr rfl
  intro y _
  apply E_congr
  intro i hi
  rw [slice_pos] at hi
  simp only [hi.1, mass_slice, atom_pair]

lemma epLaw.H_eq_sum (X : Ω → A) :
    p.H X = ∑ x ∈ p.vals X, p.atom X x *
      (Real.log p.mass - Real.log (p.atom X x)) :=
  p.E_eq_sum X (fun x => Real.log p.mass - Real.log (p.atom X x))

lemma epLaw.H_nn (X : Ω → A) : 0 ≤ p.H X := by
  rw [H_eq_sum]
  exact sum_nonneg fun x hx => mul_nonneg (p.atom_nn _ _)
    (sub_nonneg.mpr (Real.log_le_log (p.atom_pos_of_mem hx) (p.atom_le_mass _ _)))

lemma epLaw.Hc_nn (X : Ω → A) (Y : Ω → B) : 0 ≤ p.Hc X Y := by
  rw [Hc_eq_sum]
  exact sum_nonneg fun _ _ => H_nn _ _

end EPLaws

section EPChains
open Finset
open scoped Classical
variable {Ω A B C D : Type*} [Fintype Ω] (p : epLaw Ω)

lemma epLaw.atom_le_of_ref {X : Ω → A} {Y : Ω → B} (h : p.Ref X Y)
    {i : Ω} (hi : 0 < p.w i) : p.atom X (X i) ≤ p.atom Y (Y i) := by
  unfold atom mass
  apply sum_le_sum
  intro j _
  by_cases hji : X j = X i
  · rcases (p.nn j).eq_or_lt with he|hj
    · simp [slice_w,← he]
    · simp [slice_w,hji, h j i hj hi hji]
  · simpa only [slice_w, ite_eq_right hji] using (p.slice Y (Y i)).nn j

lemma epLaw.H_le_of_ref {X : Ω → A} {Y : Ω → B} (h : p.Ref X Y) : p.H Y ≤ p.H X := by
  apply E_mono
  intro i hi
  exact sub_le_sub_left (Real.log_le_log (p.atom_pos X hi) (p.atom_le_of_ref h hi)) _

lemma epLaw.H_eq_of_ref {X : Ω → A} {Y : Ω → B} (h : p.Ref X Y) (g : p.Ref Y X) :
    p.H X = p.H Y :=
  le_antisymm (p.H_le_of_ref g) (p.H_le_of_ref h)

lemma epLaw.H_congr {X Y : Ω → A} (h : ∀ i, 0 < p.w i → X i = Y i) :
    p.H X = p.H Y := by
  apply H_eq_of_ref
  · intro i j hi hj e
    simpa only [h i hi, h j hj] using e
  · intro i j hi hj e
    simpa only [h i hi, h j hj] using e

lemma epLaw.H_joint_swap (X : Ω → A) (Y : Ω → B) :
    p.H (epJoint X Y) = p.H (epJoint Y X) :=
  p.H_eq_of_ref ((p.ref_snd X Y).pair (p.ref_fst X Y))
    ((p.ref_snd Y X).pair (p.ref_fst Y X))

lemma epLaw.H_joint_assoc (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.H (epJoint X (epJoint Y Z)) = p.H (epJoint (epJoint X Y) Z) := by
  apply H_eq_of_ref <;> intro i j hi hj h <;> simpa [epJoint_apply,and_assoc] using h

lemma epLaw.H_const (x : A) : p.H (fun _ => x) = 0 := by
  have he : p.atom (fun _ => x) x = p.mass := by simp [atom, mass,slice_w]
  simp [H,he,E_const]

lemma epLaw.Hc_of_ref {X : Ω → A} {Y : Ω → B} (h : p.Ref Y X) :
    p.Hc X Y = 0 := by
  rw [Hc, p.H_eq_of_ref (p.ref_fst Y X) ((p.ref_refl _).pair h), sub_self]

lemma epLaw.Hc_self (X : Ω → A) : p.Hc X X = 0 :=
  p.Hc_of_ref (p.ref_refl X)

lemma epLaw.Hc_const (X : Ω → A) (y : B) : p.Hc X (fun _ => y) = p.H X := by
  rw [Hc, H_const, sub_zero]
  exact p.H_eq_of_ref (p.ref_snd _ _) (epLaw.Ref.pair (fun _ _ _ _ _ => rfl) (p.ref_refl _))

lemma epLaw.H_chain (X : Ω → A) (Y : Ω → B) :
    p.H (epJoint X Y) = p.H X + p.Hc Y X := by
  unfold Hc
  ring

lemma epLaw.Hc_chain (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc (epJoint X Y) Z = p.Hc X Z + p.Hc Y (epJoint Z X) := by
  unfold Hc
  rw [H_joint_assoc]
  ring

lemma epLaw.Hc_joint_swap (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc (epJoint X Y) Z = p.Hc (epJoint Y X) Z := by
  rw [Hc_eq_sum, Hc_eq_sum]
  exact sum_congr rfl fun _ _ => H_joint_swap _ _ _

lemma epLaw.Hc_joint_eq_sum (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc X (epJoint Z Y) = ∑ z ∈ p.vals Z, (p.slice Z z).Hc X Y := by
  rw [eq_sub_of_add_eq' (p.Hc_chain Y X Z).symm, Hc_eq_sum, Hc_eq_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => rfl

lemma epLaw.Hc_joint_symm (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc X (epJoint Z Y) = p.Hc X (epJoint Y Z) := by
  unfold Hc
  congr 1
  · apply H_eq_of_ref <;> intro i j hi hj h <;> simp only [epJoint_apply, Prod.mk.injEq] at * <;>
      exact ⟨h.1.symm,h.2⟩
  · exact p.H_joint_swap Z Y

lemma epLaw.Hc_le_of_ref {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (h : p.Ref (epJoint Z X) Y) : p.Hc Y Z ≤ p.Hc X Z :=
  sub_le_sub (p.H_le_of_ref ((p.ref_fst Z X).pair h)) le_rfl

lemma epLaw.Hc_eq_of_ref {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (h : p.Ref (epJoint Z X) Y) (g : p.Ref (epJoint Z Y) X) : p.Hc X Z = p.Hc Y Z :=
  le_antisymm (p.Hc_le_of_ref g) (p.Hc_le_of_ref h)

lemma epLaw.Hc_congr {X Y : Ω → A} (Z : Ω → C)
    (h : ∀ i, 0 < p.w i → X i = Y i) : p.Hc X Z = p.Hc Y Z := by
  unfold Hc
  rw [p.H_congr (X:=epJoint Z X) (Y:=epJoint Z Y) (fun i hi => by simp [epJoint_apply,h i hi])]

lemma epLaw.Hc_right_eq_of_ref (X : Ω → A) {Y : Ω → B} {Z : Ω → C}
    (h : p.Ref Y Z) (g : p.Ref Z Y) : p.Hc X Y = p.Hc X Z := by
  unfold Hc
  rw [p.H_eq_of_ref h g]
  congr 1
  exact p.H_eq_of_ref (((p.ref_fst Y X).trans h).pair (p.ref_snd _ _))
    (((p.ref_fst Z X).trans g).pair (p.ref_snd _ _))

lemma epLaw.H_le_cost (X : Ω → A) (q : A → ℝ) {M : ℝ} (hM : 0 < M)
    (hq : ∀ x ∈ p.vals X, 0 < q x)
    (hs : ∑ x ∈ p.vals X, q x ≤ M) :
    p.H X ≤ p.E (fun i => Real.log M - Real.log (q (X i))) := by
  rw [H_eq_sum, p.E_eq_sum X (fun x => Real.log M - Real.log (q x))]
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ p.vals X, (p.mass / M * q x - p.atom X x) := by
      apply sum_le_sum
      intro x hx
      have ha := p.atom_pos_of_mem hx
      have hb := hq x hx
      have hm := ha.trans_le (p.atom_le_mass _ _)
      have hd := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos (div_pos hm hM) hb) ha)
      rw [Real.log_div (mul_pos (div_pos hm hM) hb).ne' ha.ne',
        Real.log_mul (div_pos hm hM).ne' hb.ne', Real.log_div hm.ne' hM.ne'] at hd
      have ht := mul_le_mul_of_nonneg_right hd ha.le
      simp only [sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at ht
      linarith
    _ ≤ 0 := by
      rw [sum_sub_distrib, ← mul_sum, sum_atom]
      apply sub_nonpos.mpr
      exact (mul_le_mul_of_nonneg_left hs (div_nonneg p.mass_nn hM.le)).trans
        (div_mul_cancel₀ _ hM.ne').le

lemma epLaw.Hc_le_cost (X : Ω → A) (Y : Ω → B) (q : B → A → ℝ) (M : B → ℝ)
    (hM : ∀ y ∈ p.vals Y, 0 < M y)
    (hq : ∀ y ∈ p.vals Y, ∀ x ∈ (p.slice Y y).vals X, 0 < q y x)
    (hs : ∀ y ∈ p.vals Y, ∑ x ∈ (p.slice Y y).vals X, q y x ≤ M y) :
    p.Hc X Y ≤ p.E (fun i => Real.log (M (Y i)) - Real.log (q (Y i) (X i))) := by
  rw [Hc_eq_sum, ← p.sum_slice_E Y]
  apply sum_le_sum
  intro y hy
  refine ((p.slice Y y).H_le_cost X (q y) (hM y hy) (hq y hy) (hs y hy)).trans_eq ?_
  apply E_congr
  intro i hi
  simp only [((p.slice_pos _ _ _).mp hi).1]

lemma epLaw.H_le_card (X : Ω → A) {M : ℝ} (hM : 0 < M)
    (hs : ((p.vals X).card : ℝ) ≤ M) : p.H X ≤ p.mass * Real.log M := by
  simpa [E_const] using p.H_le_cost X (fun _ => 1) hM (by simp) (by simpa using hs)

lemma epLaw.Hc_le_card (X : Ω → A) (Y : Ω → B) {M : ℝ} (hM : 0 < M)
    (hs : ∀ y ∈ p.vals Y, (((p.slice Y y).vals X).card : ℝ) ≤ M) :
    p.Hc X Y ≤ p.mass * Real.log M := by
  simpa [E_const] using p.Hc_le_cost X Y (fun _ _ => 1) (fun _ => M) (by intros; exact hM)
    (by simp) (by simpa using hs)

lemma epLaw.H_le_fintype [Fintype A] [Nonempty A] (X : Ω → A) :
    p.H X ≤ p.mass * Real.log (Fintype.card A) :=
  p.H_le_card X (by positivity) (by exact_mod_cast card_le_univ _)

lemma epLaw.Hc_le_H (X : Ω → A) (Y : Ω → B) : p.Hc X Y ≤ p.H X := by
  apply p.Hc_le_cost X Y (fun _ => p.atom X) (fun _ => p.mass)
  · intro y hy
    exact (p.atom_pos_of_mem hy).trans_le (p.atom_le_mass _ _)
  · intro y _ x hx
    obtain ⟨i,hi,rfl⟩ := (p.slice Y y).mem_vals.mp hx
    exact p.atom_pos X ((p.slice_pos _ _ _).mp hi).2
  · intro y _
    rw [← p.sum_atom X]
    apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => p.atom_nn X x)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (p.slice Y y).mem_vals.mp hx
    exact p.mem_vals_of_pos X ((p.slice_pos _ _ _).mp hi).2

lemma epLaw.Hc_le_Hc (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc X (epJoint Y Z) ≤ p.Hc X Y := by
  rw [Hc_joint_eq_sum, Hc_eq_sum]
  exact sum_le_sum fun _ _ => Hc_le_H _ _ _

lemma epLaw.Hc_antitone (X : Ω → A) {Y : Ω → B} {Z : Ω → C} (h : p.Ref Y Z) :
    p.Hc X Y ≤ p.Hc X Z := by
  rw [p.Hc_right_eq_of_ref X (h.pair (p.ref_refl _)) (p.ref_snd Z Y)]
  exact p.Hc_le_Hc X Z Y

lemma epLaw.H_subadd (X : Ω → A) (Y : Ω → B) :
    p.H (epJoint X Y) ≤ p.H X + p.H Y := by
  rw [H_chain]
  gcongr
  exact p.Hc_le_H Y X

lemma epLaw.Hc_subadd (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc (epJoint X Y) Z ≤ p.Hc X Z + p.Hc Y Z := by
  rw [Hc_chain]
  gcongr
  exact p.Hc_le_Hc Y Z X

lemma epLaw.I_nn (X : Ω → A) (Y : Ω → B) : 0 ≤ p.I X Y :=
  sub_nonneg.mpr (p.Hc_le_H X Y)

lemma epLaw.Ic_nn (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : 0 ≤ p.Ic X Y Z :=
  sub_nonneg.mpr (p.Hc_le_Hc X Z Y)

lemma epLaw.I_symm (X : Ω → A) (Y : Ω → B) : p.I X Y = p.I Y X := by
  unfold I Hc
  rw [p.H_joint_swap X Y]
  ring

lemma epLaw.Ic_symm (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Ic X Y Z = p.Ic Y X Z := by
  unfold Ic
  have h := p.Hc_joint_swap X Y Z
  rw [Hc_chain, Hc_chain] at h
  linarith

lemma epLaw.I_le_of_ref (X : Ω → A) {Y : Ω → B} {Z : Ω → C} (h : p.Ref Y Z) :
    p.I X Z ≤ p.I X Y :=
  sub_le_sub_left (p.Hc_antitone X h) _

lemma epLaw.Ic_eq_sum (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Ic X Y Z = ∑ z ∈ p.vals Z, (p.slice Z z).I X Y := by
  rw [Ic, Hc_joint_eq_sum, Hc_eq_sum, ← sum_sub_distrib]
  rfl

lemma epLaw.I_chain (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.I X (epJoint Y Z) = p.I X Y + p.Ic X Z Y := by
  unfold I Ic
  ring

end EPChains

section EPOps
open Finset
open scoped Classical
variable {Ω Γ A B C D : Type*} [Fintype Ω] [Fintype Γ] (p : epLaw Ω)

noncomputable def epLaw.norm : epLaw Ω :=
  p.scale p.mass⁻¹ (inv_nonneg.mpr p.mass_nn)

noncomputable def epUniform (Ω : Type*) [Fintype Ω] : epLaw Ω :=
  ⟨fun _ => (Fintype.card Ω : ℝ)⁻¹, fun _ => by positivity⟩

lemma epLaw.mass_scale (c : ℝ) (hc : 0 ≤ c) :
    (p.scale c hc).mass = c * p.mass := by simp [scale,mass,mul_sum]

lemma epLaw.atom_scale (c : ℝ) (hc : 0 ≤ c) (X : Ω → A) (x : A) :
    (p.scale c hc).atom X x = c * p.atom X x := by
  simp [slice_w,scale,atom,mass,mul_sum,mul_ite]

lemma epLaw.E_scale (c : ℝ) (hc : 0 ≤ c) (f : Ω → ℝ) :
    (p.scale c hc).E f = c * p.E f := by simp [scale,E,mul_sum,mul_assoc]

lemma epLaw.H_scale (c : ℝ) (hc : 0 ≤ c) (X : Ω → A) :
    (p.scale c hc).H X = c * p.H X := by
  simp only [H,E_scale,mass_scale,atom_scale]
  rcases hc.eq_or_lt with he|hc'
  · simp [← he]
  congr 1
  apply E_congr
  intro i hi
  rw [Real.log_mul hc'.ne' (p.mass_pos hi).ne', Real.log_mul hc'.ne' (p.atom_pos X hi).ne']
  ring

lemma epLaw.Hc_scale (c : ℝ) (hc : 0 ≤ c) (X : Ω → A) (Y : Ω → B) :
    (p.scale c hc).Hc X Y = c * p.Hc X Y := by simp [H_scale,Hc,mul_sub]

lemma epLaw.I_scale (c : ℝ) (hc : 0 ≤ c) (X : Ω → A) (Y : Ω → B) :
    (p.scale c hc).I X Y = c * p.I X Y := by simp [H_scale,Hc_scale,I,mul_sub]

lemma epLaw.norm_pos (hp : 0 < p.mass) (i : Ω) : 0 < p.norm.w i ↔ 0 < p.w i :=
  mul_pos_iff_of_pos_left (inv_pos.mpr hp)

lemma epLaw.mass_norm (hp : 0 < p.mass) : p.norm.mass = 1 := by
  simp [mass_scale,norm,hp.ne']

lemma epLaw.E_norm (f : Ω → ℝ) : p.norm.E f = p.mass⁻¹ * p.E f :=
  p.E_scale _ _ _

lemma epLaw.H_norm (X : Ω → A) : p.norm.H X = p.mass⁻¹ * p.H X :=
  p.H_scale _ _ _

lemma epLaw.Hc_norm (X : Ω → A) (Y : Ω → B) :
    p.norm.Hc X Y = p.mass⁻¹ * p.Hc X Y := p.Hc_scale _ _ _ _

lemma epLaw.I_norm (X : Ω → A) (Y : Ω → B) :
    p.norm.I X Y = p.mass⁻¹ * p.I X Y := p.I_scale _ _ _ _

lemma epLaw.mass_uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    (epUniform Ω).mass = 1 := by
  simp [mass,epUniform,Fintype.card_ne_zero]

lemma epLaw.E_uniform (f : Ω → ℝ) :
    (epUniform Ω).E f = (Fintype.card Ω : ℝ)⁻¹ * ∑ i, f i := by
  simp only [E, epUniform,mul_sum]

omit [Fintype Ω] [Fintype Γ] in
lemma epLaw.prod_w (q : epLaw Γ) (i : Ω × Γ) :
    (p.prod q).w i = p.w i.1 * q.w i.2 := rfl

omit [Fintype Ω] [Fintype Γ] in
lemma epLaw.prod_pos (q : epLaw Γ) (i : Ω × Γ) :
    0 < (p.prod q).w i ↔ 0 < p.w i.1 ∧ 0 < q.w i.2 := by
  rw [prod_w, mul_pos_iff]
  simp [(p.nn i.1).not_gt, (q.nn i.2).not_gt]

lemma epLaw.mass_prod (q : epLaw Γ) :
    (p.prod q).mass = p.mass * q.mass := by
  simp only [mass,Fintype.sum_prod_type,prod_w,sum_mul,mul_sum]
  exact sum_comm

lemma epLaw.E_prod (q : epLaw Γ) (f : Ω × Γ → ℝ) :
    (p.prod q).E f = p.E (fun i => q.E fun j => f (i,j)) := by
  simp only [E,Fintype.sum_prod_type,prod_w,mul_sum,mul_assoc]

lemma epLaw.E_prod' (q : epLaw Γ) (f : Ω × Γ → ℝ) :
    (p.prod q).E f = q.E (fun j => p.E fun i => f (i,j)) := by
  simp only [E,Fintype.sum_prod_type,prod_w,mul_sum,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma epLaw.E_prod_fst (q : epLaw Γ) (f : Ω → ℝ) :
    (p.prod q).E (fun i => f i.1) = q.mass * p.E f := by
  rw [E_prod, funext (fun i => q.E_const (f i)), mul_E]

lemma epLaw.E_prod_snd (q : epLaw Γ) (f : Γ → ℝ) :
    (p.prod q).E (fun i => f i.2) = p.mass * q.E f := by
  rw [E_prod]
  exact p.E_const (q.E f)

lemma epLaw.atom_eq_E (X : Ω → A) (x : A) :
    p.atom X x = p.E (fun i => if X i = x then 1 else 0) := by
  simp [slice_w,atom,mass,E,mul_ite]

lemma epLaw.H_eq_of_E (q : epLaw Γ) (X : Ω → A) (Y : Γ → A)
    (h : ∀ f : A → ℝ, p.E (fun i => f (X i)) = q.E (fun j => f (Y j))) :
    p.H X = q.H Y := by
  have hm : p.mass = q.mass := by simpa [E_const] using h (fun _ => 1)
  have he : p.atom X = q.atom Y := by
    ext x
    rw [atom_eq_E,atom_eq_E]
    exact h (fun a => if a = x then 1 else 0)
  rw [H,H,hm,he]
  exact h (fun a => Real.log q.mass - Real.log (q.atom Y a))

lemma epLaw.H_prod_fst (q : epLaw Γ) (X : Ω → A) :
    (p.prod q).H (fun i => X i.1) = q.mass * p.H X := by
  rw [← p.H_scale _ q.mass_nn]
  apply H_eq_of_E
  intro f
  rw [p.E_prod_fst q (fun i => f (X i)), E_scale]

lemma epLaw.H_prod_snd (q : epLaw Γ) (X : Γ → A) :
    (p.prod q).H (fun i => X i.2) = p.mass * q.H X := by
  rw [← q.H_scale _ p.mass_nn]
  apply H_eq_of_E
  intro f
  rw [p.E_prod_snd q (fun i => f (X i)), E_scale]

lemma epLaw.Hc_prod_fst (q : epLaw Γ) (X : Ω → A) (Y : Ω → B) :
    (p.prod q).Hc (fun i => X i.1) (fun i => Y i.1) = q.mass * p.Hc X Y := by
  simp only [Hc,mul_sub,← H_prod_fst]
  rfl

omit [Fintype Ω] [Fintype Γ] in
lemma epLaw.slice_prod_fst (q : epLaw Γ) (i : Ω) :
    (p.prod q).slice Prod.fst i = (p.slice id i).prod q := by
  apply epLaw.ext
  ext j
  simp only [slice_w, prod_w, id_eq, ite_mul, zero_mul]

lemma epLaw.Hc_prod_fiber (q : epLaw Γ) (X : Ω × Γ → A) :
    (p.prod q).Hc X Prod.fst = p.E (fun i => q.H (fun j => X (i,j))) := by
  rw [Hc_eq_sum, ← p.sum_slice_E id]
  have hv : (p.prod q).vals Prod.fst ⊆ p.vals id := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := (p.prod q).mem_vals.mp hi
    exact p.mem_vals_of_pos id ((p.prod_pos q j).mp hj).1
  rw [sum_subset hv (f:=fun i => ((p.prod q).slice Prod.fst i).H X) (by
    intro i _ hi
    have hz : ((p.prod q).slice Prod.fst i).mass = 0 := by
      unfold mass
      apply sum_eq_zero
      intro j _
      exact le_antisymm (le_of_not_gt (fun h => hi ((p.prod q).mem_vals.mpr
        ⟨j,(((p.prod q).slice_pos _ _ _).mp h).2,(((p.prod q).slice_pos _ _ _).mp h).1⟩)))
         (epLaw.nn _ _)
    have hzero := hz
    unfold H E
    apply sum_eq_zero
    intro j _
    rw [le_antisymm (((p.prod q).slice Prod.fst i).w_le_mass j |>.trans hzero.le)
      (((p.prod q).slice Prod.fst i).nn j), zero_mul])]
  apply sum_congr rfl
  intro i _
  rw [slice_prod_fst]
  have he : ((p.slice id i).prod q).H X =
      ((p.slice id i).prod q).H (fun j => X (i,j.2)) := by
    apply H_congr
    intro j hj
    have he := ((p.slice id i).prod_pos q j).mp hj
    have hf : j.1 = i := ((p.slice_pos id _ _).mp he.1).1
    rw [← hf]
  rw [he, (p.slice id i).H_prod_snd q (fun j => X (i,j)), mass_slice]
  exact (p.slice_E_eq (fun j _ h => by rw [show j = i from h])).symm

end EPOps
