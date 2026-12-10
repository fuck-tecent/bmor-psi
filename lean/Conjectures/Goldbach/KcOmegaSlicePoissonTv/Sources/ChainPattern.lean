import Mathlib

-- Source: KcOmegaChainPattern by orangentle.
section
namespace KcChainPattern

open Finset
open scoped BigOperators Classical

noncomputable section

private def grStep (H : Finset ℕ) : ℕ → ℕ :=
  fun t => Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ H})
    (fun _ gt => sInf {h : ℕ | h ∈ H ∧ gt + 3 ≤ h}) t

private lemma grStep_zero (H : Finset ℕ) :
    grStep H 0 = sInf {h : ℕ | h ∈ H} := rfl

private lemma grStep_succ (H : Finset ℕ) (t : ℕ) :
    grStep H (t + 1) = sInf {h : ℕ | h ∈ H ∧ grStep H t + 3 ≤ h} := rfl

private lemma grStep_step_ge {H : Finset ℕ} (h0 : 0 ∉ H) {t : ℕ}
    (hmem : grStep H (t + 1) ∈ H) : grStep H t + 3 ≤ grStep H (t + 1) := by
  let S : Set ℕ := {h : ℕ | h ∈ H ∧ grStep H t + 3 ≤ h}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hz : grStep H (t + 1) = 0 := by
      rw [grStep_succ]
      change sInf S = 0
      rw [hemp, Nat.sInf_empty]
    rw [hz] at hmem
    exact h0 hmem
  exact (Nat.sInf_mem hne).2

private lemma grStep_strictMono {H : Finset ℕ} (h0 : 0 ∉ H) {k : ℕ}
    (hall : ∀ i ∈ Finset.range k, grStep H i ∈ H) {i j : ℕ}
    (hij : i < j) (hjk : j < k) : grStep H i < grStep H j := by
  induction j with
  | zero => omega
  | succ m ih =>
    have hm_mem : grStep H (m + 1) ∈ H := hall (m + 1) (Finset.mem_range.mpr hjk)
    have hstep : grStep H m + 3 ≤ grStep H (m + 1) := grStep_step_ge h0 hm_mem
    by_cases him : i = m
    · subst him
      omega
    · have him' : i < m := by omega
      have h1 := ih him' (by omega)
      omega

private lemma grStep_eq_orderEmb {H J : Finset ℕ} {k : ℕ} (h0 : 0 ∉ H)
    (hcard : J.card = k) (hall : ∀ i ∈ Finset.range k, grStep H i ∈ H)
    (himg : (Finset.range k).image (grStep H) = J) :
    ∀ t (ht : t < k), grStep H t = (J.orderEmbOfFin hcard) ⟨t, ht⟩ := by
  let f : Fin k ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun i : Fin k => grStep H i.val) (fun i j hij =>
      grStep_strictMono h0 hall hij j.isLt)
  have hrange : Set.range f = (J : Set ℕ) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, ← himg, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have heq : ⇑f = ⇑(J.orderEmbOfFin hcard) := Finset.orderEmbOfFin_unique hcard (fun i => by
    have : f i ∈ Set.range f := ⟨i, rfl⟩
    rw [hrange] at this
    exact this) f.strictMono
  intro t ht
  exact congrFun heq ⟨t, ht⟩

lemma part1_iff {B k : ℕ} {H J : Finset ℕ}
    (hHsub : H ⊆ Finset.Icc 1 B)
    (hJsub : J ⊆ Finset.Icc 1 B) (hJcard : J.card = k)
    (hJgap : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i) :
    ((∀ i ∈ Finset.range k, grStep H i ∈ H) ∧ (Finset.range k).image (grStep H) = J) ↔
      (J ⊆ H ∧ ∀ i ∈ (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j), i ∉ H) := by
  have h0H : 0 ∉ H := fun h => by
    have := Finset.mem_Icc.mp (hHsub h)
    omega
  let e : Fin k ↪o ℕ := J.orderEmbOfFin hJcard
  have he_mem : ∀ t : Fin k, e t ∈ J := fun t => Finset.orderEmbOfFin_mem J hJcard t
  have he_gap : ∀ {a b : Fin k}, a < b → e a + 3 ≤ e b := by
    intro a b hab
    have hlt : e a < e b := e.strictMono hab
    have hne : e a ≠ e b := ne_of_lt hlt
    rcases hJgap (e a) (he_mem a) (e b) (he_mem b) hne with h1 | h2
    · omega
    · omega
  constructor
  · rintro ⟨hall, himg⟩
    have hgr_eq := grStep_eq_orderEmb h0H hJcard hall himg
    constructor
    · intro j hj
      rw [← himg] at hj
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
      exact hall t ht
    · intro i hi hiH
      rcases Finset.mem_filter.mp hi with ⟨_, hgap_i, j₀, hj₀J, hij₀⟩
      have hex : ∃ t : Fin k, i < e t := by
        have hmem_range : j₀ ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hj₀J
        obtain ⟨t, rfl⟩ := hmem_range
        exact ⟨t, hij₀⟩
      let S : Set ℕ := {t : ℕ | ∃ ht : t < k, i < e ⟨t, ht⟩}
      have hSne : S.Nonempty := by
        obtain ⟨⟨t, ht⟩, hlt⟩ := hex
        exact ⟨t, ht, hlt⟩
      let t₀ := sInf S
      obtain ⟨ht₀k, hit₀⟩ := Nat.sInf_mem hSne
      cases ht₀ : t₀ with
      | zero =>
        have hlt0 : i < grStep H 0 := by
          rw [hgr_eq 0 (by omega)]
          have hsub : (⟨t₀, ht₀k⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext ht₀
          rw [← hsub]
          exact hit₀
        have hle0 : grStep H 0 ≤ i := Nat.sInf_le hiH
        omega
      | succ m =>
        have hm_lt : m < k := by omega
        have hnot_lt : ¬ (i < e ⟨m, hm_lt⟩) := by
          intro hlt
          have hmemS : m ∈ S := ⟨hm_lt, hlt⟩
          have hle : t₀ ≤ m := Nat.sInf_le hmemS
          omega
        have hge_m : e ⟨m, hm_lt⟩ ≤ i := by omega
        have hgap_m : i < e ⟨m, hm_lt⟩ ∨ e ⟨m, hm_lt⟩ + 3 ≤ i := hgap_i (e ⟨m, hm_lt⟩) (he_mem ⟨m, hm_lt⟩)
        have hge3 : grStep H m + 3 ≤ i := by
          rw [hgr_eq m hm_lt]
          change (J.orderEmbOfFin hJcard) ⟨m, hm_lt⟩ + 3 ≤ i
          change e ⟨m, hm_lt⟩ + 3 ≤ i
          omega
        have hle_succ : grStep H (m + 1) ≤ i := by
          rw [grStep_succ]
          exact Nat.sInf_le ⟨hiH, hge3⟩
        have hlt_succ : i < grStep H (m + 1) := by
          rw [hgr_eq (m + 1) (by omega)]
          have hsub : (⟨t₀, ht₀k⟩ : Fin k) = ⟨m + 1, by omega⟩ := Fin.ext ht₀
          rw [← hsub]
          exact hit₀
        omega
  · rintro ⟨hJH, hZdisj⟩
    have hgr_eq : ∀ t (ht : t < k), grStep H t = e ⟨t, ht⟩ := by
      intro t
      induction t with
      | zero =>
        intro h0k
        have he0H : e ⟨0, h0k⟩ ∈ H := hJH (he_mem ⟨0, h0k⟩)
        have hle : grStep H 0 ≤ e ⟨0, h0k⟩ := Nat.sInf_le he0H
        have hge : e ⟨0, h0k⟩ ≤ grStep H 0 := by
          apply le_csInf ⟨e ⟨0, h0k⟩, he0H⟩
          intro h hh
          by_contra hlt
          have hlt' : h < e ⟨0, h0k⟩ := by omega
          have hlt_all : ∀ j ∈ J, h < j := by
            intro j hj
            have hmem_r : j ∈ Set.range e := by
              rw [Finset.range_orderEmbOfFin]
              exact hj
            obtain ⟨u, rfl⟩ := hmem_r
            have h0le : (⟨0, h0k⟩ : Fin k) ≤ u := Nat.zero_le u.val
            have he0le : e ⟨0, h0k⟩ ≤ e u := e.monotone h0le
            omega
          have hmemZ : h ∈ (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j) := by
            exact Finset.mem_filter.mpr ⟨hHsub hh, fun j hj => Or.inl (hlt_all j hj), e ⟨0, h0k⟩, he_mem ⟨0, h0k⟩, hlt'⟩
          exact hZdisj h hmemZ hh
        omega
      | succ m ih =>
        intro hm1k
        have hm_eq : grStep H m = e ⟨m, by omega⟩ := ih (by omega)
        have hstep : grStep H m + 3 ≤ e ⟨m + 1, hm1k⟩ := by
          rw [hm_eq]
          exact he_gap (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm1k⟩ by simp)
        have he_m1H : e ⟨m + 1, hm1k⟩ ∈ H := hJH (he_mem ⟨m + 1, hm1k⟩)
        have hle : grStep H (m + 1) ≤ e ⟨m + 1, hm1k⟩ := by
          rw [grStep_succ]
          exact Nat.sInf_le ⟨he_m1H, hstep⟩
        have hge : e ⟨m + 1, hm1k⟩ ≤ grStep H (m + 1) := by
          rw [grStep_succ]
          have hne : ({h : ℕ | h ∈ H ∧ grStep H m + 3 ≤ h}).Nonempty := ⟨e ⟨m + 1, hm1k⟩, he_m1H, hstep⟩
          apply le_csInf hne
          rintro h ⟨hhH, hhge⟩
          by_contra hlt
          have hlt' : h < e ⟨m + 1, hm1k⟩ := by omega
          have hgap_all : ∀ j ∈ J, h < j ∨ j + 3 ≤ h := by
            intro j hj
            have hmem_r : j ∈ Set.range e := by
              rw [Finset.range_orderEmbOfFin]
              exact hj
            obtain ⟨u, rfl⟩ := hmem_r
            by_cases hum : u.val ≤ m
            · right
              have hule : u ≤ ⟨m, by omega⟩ := hum
              have heule : e u ≤ e ⟨m, by omega⟩ := e.monotone hule
              rw [hm_eq] at hhge
              omega
            · left
              have hm1le : (⟨m + 1, hm1k⟩ : Fin k) ≤ u := by
                show m + 1 ≤ u.val
                omega
              have hem1le : e ⟨m + 1, hm1k⟩ ≤ e u := e.monotone hm1le
              omega
          have hmemZ : h ∈ (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j) :=
            Finset.mem_filter.mpr ⟨hHsub hhH, hgap_all, e ⟨m + 1, hm1k⟩, he_mem ⟨m + 1, hm1k⟩, hlt'⟩
          exact hZdisj h hmemZ hhH
        omega
    constructor
    · intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      rw [hgr_eq i hik]
      exact hJH (he_mem ⟨i, hik⟩)
    · ext x
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hgr_eq i hi]
        exact he_mem ⟨i, hi⟩
      · intro hx
        have hmem_r : x ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hx
        obtain ⟨⟨i, hi⟩, rfl⟩ := hmem_r
        exact ⟨i, hi, hgr_eq i hi⟩

lemma part3_typical {B k : ℕ} {H : Finset ℕ}
    (hHsub : H ⊆ Finset.Icc 1 B) (hcard : k ≤ H.card)
    (hgap : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i) :
    ∀ i ∈ Finset.range k, grStep H i ∈ H := by
  let e : Fin H.card ↪o ℕ := H.orderEmbOfFin rfl
  have he_mem : ∀ t : Fin H.card, e t ∈ H := fun t => Finset.orderEmbOfFin_mem H rfl t
  have hgr_eq : ∀ t (ht : t < k), grStep H t = e ⟨t, lt_of_lt_of_le ht hcard⟩ := by
    intro t
    induction t with
    | zero =>
      intro h0k
      have h0c : 0 < H.card := lt_of_lt_of_le h0k hcard
      have hle : grStep H 0 ≤ e ⟨0, h0c⟩ := Nat.sInf_le (he_mem ⟨0, h0c⟩)
      have hge : e ⟨0, h0c⟩ ≤ grStep H 0 := by
        apply le_csInf ⟨e ⟨0, h0c⟩, he_mem ⟨0, h0c⟩⟩
        intro h hh
        have hmem_r : h ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hh
        obtain ⟨u, rfl⟩ := hmem_r
        exact e.monotone (show (⟨0, h0c⟩ : Fin H.card) ≤ u from Nat.zero_le u.val)
      omega
    | succ m ih =>
      intro hm1k
      have hmc : m < H.card := lt_of_lt_of_le (by omega) hcard
      have hm1c : m + 1 < H.card := lt_of_lt_of_le hm1k hcard
      have hm_eq : grStep H m = e ⟨m, hmc⟩ := ih (by omega)
      have hlt : e ⟨m, hmc⟩ < e ⟨m + 1, hm1c⟩ := e.strictMono (by simp)
      have hstep : grStep H m + 3 ≤ e ⟨m + 1, hm1c⟩ := by
        rw [hm_eq]
        rcases hgap (e ⟨m, hmc⟩) (he_mem ⟨m, hmc⟩) (e ⟨m + 1, hm1c⟩) (he_mem ⟨m + 1, hm1c⟩) (ne_of_lt hlt) with h1 | h2
        · omega
        · omega
      have hle : grStep H (m + 1) ≤ e ⟨m + 1, hm1c⟩ := by
        rw [grStep_succ]
        exact Nat.sInf_le ⟨he_mem ⟨m + 1, hm1c⟩, hstep⟩
      have hge : e ⟨m + 1, hm1c⟩ ≤ grStep H (m + 1) := by
        rw [grStep_succ]
        have hne : ({h : ℕ | h ∈ H ∧ grStep H m + 3 ≤ h}).Nonempty := ⟨e ⟨m + 1, hm1c⟩, he_mem ⟨m + 1, hm1c⟩, hstep⟩
        apply le_csInf hne
        rintro h ⟨hh, hhge⟩
        have hmem_r : h ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hh
        obtain ⟨u, rfl⟩ := hmem_r
        have hmu : m < u.val := by
          by_contra hle_u
          have : u ≤ ⟨m, hmc⟩ := by show u.val ≤ m; omega
          have := e.monotone this
          rw [hm_eq] at hhge
          omega
        exact e.monotone (show (⟨m + 1, hm1c⟩ : Fin H.card) ≤ u by show m + 1 ≤ u.val; omega)
      omega
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  rw [hgr_eq i hik]
  exact he_mem ⟨i, lt_of_lt_of_le hik hcard⟩

lemma prod_dvd_of_primes {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hprime : ∀ i ∈ s, Nat.Prime (f i)) (hinj : Set.InjOn f s) {n : ℕ} :
    (∏ i ∈ s, f i) ∣ n ↔ ∀ i ∈ s, f i ∣ n := by
  constructor
  · intro hdvd i hi
    exact dvd_trans (Finset.dvd_prod_of_mem f hi) hdvd
  · revert hprime hinj
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ _
      simp
    | @insert x t hxt ih =>
      intro hprime hinj hall
      rw [Finset.prod_insert hxt]
      have hx_dvd : f x ∣ n := hall x (Finset.mem_insert_self x t)
      have ht_dvd : (∏ i ∈ t, f i) ∣ n :=
        ih (fun i hi => hprime i (Finset.mem_insert_of_mem hi))
           (hinj.mono (by intro y hy; exact Finset.mem_insert_of_mem hy))
           (fun i hi => hall i (Finset.mem_insert_of_mem hi))
      have hcop : Nat.Coprime (f x) (∏ i ∈ t, f i) := by
        apply Nat.Coprime.prod_right
        intro y hy
        have hne : f x ≠ f y := fun h => hxt (hinj (Finset.mem_insert_self x t) (Finset.mem_insert_of_mem hy) h ▸ hy)
        exact (Nat.coprime_primes (hprime x (Finset.mem_insert_self x t)) (hprime y (Finset.mem_insert_of_mem hy))).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd hx_dvd ht_dvd

lemma prime_dvd_div_iff_of_coprime {p a n : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime p a) (han : a ∣ n) : p ∣ n / a ↔ p ∣ n := by
  constructor
  · intro h
    have hn : a * (n / a) = n := Nat.mul_div_cancel' han
    rw [← hn]
    exact dvd_mul_of_dvd_right h a
  · intro h
    have hn : a * (n / a) = n := Nat.mul_div_cancel' han
    rw [← hn] at h
    exact (hp.dvd_mul.mp h).resolve_left (fun hpa => by
      have := hcop.eq_one_of_dvd hpa
      exact hp.ne_one this)

end
end KcChainPattern

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.KcOmegaChainPattern : (by
  classical
  exact
    ∀ (b : ℤ) (lam : ℝ) (B k : ℕ), b ≠ 0 → 1 ≤ lam → 1 ≤ k → k ≤ B →
      let P : ℕ → Finset ℕ := fun i => (Finset.range (Nat.floor (Real.exp (((2:ℕ)^i : ℝ) * lam)) + 1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b))
      let omega : ℕ → ℕ → ℕ := fun i n => ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b) ∧ p ∣ n)).card
      let Hn : ℕ → Finset ℕ := fun n => (Finset.Icc 1 B).filter (fun i => 1 ≤ omega i n)
      let gr : ℕ → ℕ → ℕ := fun n t => Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ Hn n}) (fun t' gt => sInf {h : ℕ | h ∈ Hn n ∧ gt + 3 ≤ h}) t
      let chains : Finset (Finset ℕ) := (Finset.powersetCard k (Finset.Icc 1 B)).filter (fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i)
      let AJ : Finset ℕ → Finset ℕ := fun J => (Fintype.piFinset (fun j : J => P j)).image (fun f => ∏ j : J, f j)
      let ZJ : Finset ℕ → Finset ℕ := fun J => (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j)
      let psiJ : Finset ℕ → ℕ → ℝ := fun J h => ∏ i ∈ ZJ J, if omega i h = 0 then 1 else 0
      let gJ : Finset ℕ → ℕ → ℝ := fun J h => psiJ J h * ∏ j ∈ J, 1 / ((omega j h : ℝ) + 1)
      let PhiJ : Finset ℕ → ℕ → ℕ := fun J n => if (∀ i ∈ Finset.range k, gr n i ∈ Hn n) ∧ (Finset.range k).image (fun i => gr n i) = J then 1 else 0
      ∀ n : ℕ, 1 ≤ n →
        (∀ J ∈ chains, PhiJ J n = 1 ↔ ((∀ j ∈ J, 1 ≤ omega j n) ∧ (∀ i ∈ ZJ J, omega i n = 0))) ∧
        (∀ J ∈ chains, 0 ≤ (∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a)) ∧ (∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a)) ≤ (PhiJ J n : ℝ) ∧ ((∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ P i) → ¬ (p ^ 2 ∣ n)) → (∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a)) = (PhiJ J n : ℝ))) ∧
        (((Hn n).card ≥ k ∧ ∀ i ∈ Hn n, ∀ j ∈ Hn n, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i) → (∀ i ∈ Finset.range k, gr n i ∈ Hn n)) ∧
        (∑ J ∈ chains, ∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a)) ≤ 1) := by
  classical
  intro b lam B k hb hlam hk hkB P omega Hn gr chains AJ ZJ psiJ gJ PhiJ n hn1
  have hP_prime : ∀ i p, p ∈ P i → Nat.Prime p := by
    intro i p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hP_disj : ∀ {i j : ℕ}, 1 ≤ i → i < j → Disjoint (P i) (P j) := by
    intro i j hi hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam) := (Finset.mem_filter.mp hpi).2.2.2.1
    have h2 : Real.exp (((2 : ℕ) ^ (j - 1) : ℝ) * lam) < (p : ℝ) := (Finset.mem_filter.mp hpj).2.2.1
    have hpow : (2 : ℕ) ^ i ≤ (2 : ℕ) ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpowR : (((2 : ℕ) ^ i : ℕ) : ℝ) ≤ (((2 : ℕ) ^ (j - 1) : ℕ) : ℝ) := by exact_mod_cast hpow
    have hexp : Real.exp (((2 : ℕ) ^ i : ℝ) * lam) ≤ Real.exp (((2 : ℕ) ^ (j - 1) : ℝ) * lam) := by
      apply Real.exp_le_exp.mpr
      have hlam0 : 0 ≤ lam := by linarith
      exact mul_le_mul_of_nonneg_right (by simpa using hpowR) hlam0
    linarith
  have hP_ne_disj : ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (P i) (P j) := by
    intro i j hi hj hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hP_disj hi hlt
    · exact (hP_disj hj hgt).symm
  have homega_eq : ∀ i m, 1 ≤ m → omega i m = ((P i).filter (fun p => p ∣ m)).card := by
    intro i m hm1
    dsimp only [omega]
    congr 1
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hp, hlo, hhi, hnb, hpm⟩
      have hle_fl : p ≤ Nat.floor (Real.exp (((2 : ℕ) ^ i : ℝ) * lam)) :=
        (Nat.le_floor_iff (Real.exp_pos _).le).mpr hhi
      exact ⟨⟨by omega, hp, hlo, hhi, hnb⟩, hpm⟩
    · rintro ⟨⟨_, hp, hlo, hhi, hnb⟩, hpm⟩
      have hpm_le : p ≤ m := Nat.le_of_dvd (by omega) hpm
      exact ⟨by omega, hp, hlo, hhi, hnb, hpm⟩
  have hpart1 : ∀ J ∈ chains, PhiJ J n = 1 ↔ ((∀ j ∈ J, 1 ≤ omega j n) ∧ (∀ i ∈ ZJ J, omega i n = 0)) := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJpc, hJgap⟩
    rcases Finset.mem_powersetCard.mp hJpc with ⟨hJsub, hJcard⟩
    have hHsub : Hn n ⊆ Finset.Icc 1 B := Finset.filter_subset _ _
    have hiff := KcChainPattern.part1_iff hHsub hJsub hJcard hJgap
    have hPhi_iff : PhiJ J n = 1 ↔
        ((∀ i ∈ Finset.range k, KcChainPattern.grStep (Hn n) i ∈ Hn n) ∧
         (Finset.range k).image (KcChainPattern.grStep (Hn n)) = J) := by
      dsimp only [PhiJ]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h0 => by norm_num at h0, fun hc => absurd hc h⟩
    rw [hPhi_iff, hiff]
    constructor
    · rintro ⟨hJH, hZdisj⟩
      refine ⟨fun j hj => (Finset.mem_filter.mp (hJH hj)).2, fun i hi => ?_⟩
      have hnot : i ∉ Hn n := hZdisj i hi
      have hiB : i ∈ Finset.Icc 1 B := (Finset.mem_filter.mp hi).1
      by_contra hne0
      exact hnot (Finset.mem_filter.mpr ⟨hiB, by omega⟩)
    · rintro ⟨hJ1, hZ0⟩
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨hJsub hj, hJ1 j hj⟩, fun i hi hiH => ?_⟩
      have h1 : 1 ≤ omega i n := (Finset.mem_filter.mp hiH).2
      have h0 : omega i n = 0 := hZ0 i hi
      omega
  have hpart2 : ∀ J ∈ chains,
      0 ≤ (∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a)) ∧
      (∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a)) ≤ (PhiJ J n : ℝ) ∧
      ((∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ P i) → ¬ (p ^ 2 ∣ n)) →
        (∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a)) = (PhiJ J n : ℝ)) := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJpc, hJgap⟩
    rcases Finset.mem_powersetCard.mp hJpc with ⟨hJsub, hJcard⟩
    have hJge1 : ∀ j ∈ J, 1 ≤ j := fun j hj => (Finset.mem_Icc.mp (hJsub hj)).1
    let F_all : Finset ((j : J) → ℕ) := Fintype.piFinset (fun j : J => P j.val)
    let F_div : Finset ((j : J) → ℕ) := Fintype.piFinset (fun j : J => (P j.val).filter (fun p => p ∣ n))
    have hf_inj : ∀ f ∈ F_all, Function.Injective f := by
      intro f hf x y hxy
      by_contra hne
      have hval : x.val ≠ y.val := fun h => hne (Subtype.ext h)
      have hfx : f x ∈ P x.val := (Fintype.mem_piFinset.mp hf) x
      have hfy : f y ∈ P y.val := (Fintype.mem_piFinset.mp hf) y
      rw [hxy] at hfx
      exact Finset.disjoint_left.mp (hP_ne_disj (hJge1 x.val x.prop) (hJge1 y.val y.prop) hval) hfx hfy
    have hf_pf : ∀ f ∈ F_all, (∏ j : J, f j).primeFactors = Finset.univ.image f := by
      intro f hf
      have heq : (∏ j : J, f j) = (Finset.univ.image f).prod id := by
        rw [Finset.prod_image (fun x _ y _ h => hf_inj f hf h)]
        rfl
      rw [heq]
      apply Nat.primeFactors_prod
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      exact hP_prime j.val (f j) ((Fintype.mem_piFinset.mp hf) j)
    have hprod_inj : Set.InjOn (fun f : (j : J) → ℕ => ∏ j : J, f j) (F_all : Set ((j : J) → ℕ)) := by
      intro f hf g hg hfg
      dsimp only at hfg
      have hpf : Finset.univ.image f = Finset.univ.image g := by
        rw [← hf_pf f hf, ← hf_pf g hg, hfg]
      funext x
      have hmem : f x ∈ Finset.univ.image g := by
        rw [← hpf]
        exact Finset.mem_image_of_mem f (Finset.mem_univ x)
      obtain ⟨y, _, hgy⟩ := Finset.mem_image.mp hmem
      by_cases hxy : x = y
      · subst hxy; exact hgy.symm
      · exfalso
        have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
        have hfx : f x ∈ P x.val := (Fintype.mem_piFinset.mp hf) x
        have hgy' : g y ∈ P y.val := (Fintype.mem_piFinset.mp hg) y
        rw [hgy] at hgy'
        exact Finset.disjoint_left.mp (hP_ne_disj (hJge1 x.val x.prop) (hJge1 y.val y.prop) hval) hfx hgy'
    have hFdiv_sub : F_div ⊆ F_all := by
      intro f hf
      rw [Fintype.mem_piFinset] at hf ⊢
      intro j
      exact (Finset.mem_filter.mp (hf j)).1
    have hAJ_filter_eq : (AJ J).filter (fun a => a ∣ n) = F_div.image (fun f => ∏ j : J, f j) := by
      ext a
      simp only [AJ, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hdvd⟩
        refine ⟨f, ?_, rfl⟩
        rw [Fintype.mem_piFinset]
        intro j
        refine Finset.mem_filter.mpr ⟨(Fintype.mem_piFinset.mp hf) j, ?_⟩
        exact dvd_trans (Finset.dvd_prod_of_mem f (Finset.mem_univ j)) hdvd
      · rintro ⟨f, hf, rfl⟩
        have hf_all : f ∈ F_all := hFdiv_sub hf
        refine ⟨⟨f, hf_all, rfl⟩, ?_⟩
        rw [KcChainPattern.prod_dvd_of_primes Finset.univ f
          (fun j _ => hP_prime j.val (f j) ((Fintype.mem_piFinset.mp hf_all) j))
          (fun x _ y _ h => hf_inj f hf_all h)]
        intro j _
        exact (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf) j)).2
    have hsum_eq : (∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a)) =
        ∑ f ∈ F_div, gJ J (n / ∏ j : J, f j) := by
      rw [hAJ_filter_eq, Finset.sum_image (hprod_inj.mono (by exact_mod_cast hFdiv_sub))]
    have hpsi_nonneg : ∀ h, 0 ≤ psiJ J h := fun h =>
      Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num)
    have hg_nonneg : ∀ h, 0 ≤ gJ J h := fun h =>
      mul_nonneg (hpsi_nonneg h) (Finset.prod_nonneg (fun j _ => by positivity))
    have hnonneg : 0 ≤ ∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a) :=
      Finset.sum_nonneg (fun a _ => hg_nonneg _)
    have hterm_analysis : ∀ f ∈ F_div,
        let a := ∏ j : J, f j
        psiJ J (n / a) = psiJ J n ∧
        (∀ j ∈ J, omega j n ≤ omega j (n / a) + 1) ∧
        ((∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ P i) → ¬ (p ^ 2 ∣ n)) →
          ∀ j ∈ J, omega j (n / a) + 1 = omega j n) := by
      intro f hf
      dsimp only
      set a := ∏ j : J, f j
      have hf_all : f ∈ F_all := hFdiv_sub hf
      have ha_dvd : a ∣ n := by
        rw [KcChainPattern.prod_dvd_of_primes Finset.univ f
          (fun j _ => hP_prime j.val (f j) ((Fintype.mem_piFinset.mp hf_all) j))
          (fun x _ y _ h => hf_inj f hf_all h)]
        intro j _
        exact (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hf) j)).2
      have ha_pos : 0 < a := Finset.prod_pos (fun j _ => (hP_prime j.val (f j) ((Fintype.mem_piFinset.mp hf_all) j)).pos)
      have hdiv_pos : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
      have homega_outside : ∀ i ∈ ZJ J, omega i (n / a) = omega i n := by
        intro i hi
        have hiB : i ∈ Finset.Icc 1 B := (Finset.mem_filter.mp hi).1
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiB).1
        have hinotJ : i ∉ J := by
          intro hiJ
          have h := (Finset.mem_filter.mp hi).2.1 i hiJ
          omega
        rw [homega_eq i (n / a) hdiv_pos, homega_eq i n hn1]
        congr 1
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hpP, hpd⟩
          exact ⟨hpP, dvd_trans hpd (Nat.div_dvd_of_dvd ha_dvd)⟩
        · rintro ⟨hpP, hpn⟩
          refine ⟨hpP, ?_⟩
          have hcop : Nat.Coprime p a := by
            apply Nat.Coprime.prod_right
            intro j _
            have hne : p ≠ f j := by
              intro heq
              subst heq
              exact Finset.disjoint_left.mp (hP_ne_disj hi1 (hJge1 j.val j.prop) (fun h => hinotJ (h ▸ j.prop))) hpP ((Fintype.mem_piFinset.mp hf_all) j)
            exact (Nat.coprime_primes (hP_prime i p hpP) (hP_prime j.val (f j) ((Fintype.mem_piFinset.mp hf_all) j))).mpr hne
          exact (KcChainPattern.prime_dvd_div_iff_of_coprime (hP_prime i p hpP) hcop ha_dvd).mpr hpn
      have hpsi_eq : psiJ J (n / a) = psiJ J n := by
        dsimp only [psiJ]
        exact Finset.prod_congr rfl (fun i hi => by rw [homega_outside i hi])
      have hinside_filter : ∀ j (hj : j ∈ J),
          ((P j).filter (fun p => p ∣ n)).erase (f ⟨j, hj⟩) ⊆ (P j).filter (fun p => p ∣ n / a) ∧
          (P j).filter (fun p => p ∣ n / a) ⊆ (P j).filter (fun p => p ∣ n) ∧
          (f ⟨j, hj⟩ ∈ (P j).filter (fun p => p ∣ n)) ∧
          (¬ ((f ⟨j, hj⟩) ^ 2 ∣ n) → f ⟨j, hj⟩ ∉ (P j).filter (fun p => p ∣ n / a)) := by
        intro j hj
        let j' : J := ⟨j, hj⟩
        have hfj_mem : f j' ∈ (P j).filter (fun p => p ∣ n) := (Fintype.mem_piFinset.mp hf) j'
        have ha_split : a = f j' * ∏ x ∈ Finset.univ.erase j', f x :=
          (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j')).symm
        refine ⟨?_, ?_, hfj_mem, ?_⟩
        · intro p hp
          rcases Finset.mem_erase.mp hp with ⟨hpne, hpMem⟩
          rcases Finset.mem_filter.mp hpMem with ⟨hpP, hpn⟩
          refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
          have hcop : Nat.Coprime p a := by
            apply Nat.Coprime.prod_right
            intro x _
            have hne : p ≠ f x := by
              by_cases hxj : x = j'
              · subst hxj; exact hpne
              · intro heq
                subst heq
                have hval : j ≠ x.val := fun h => hxj (Subtype.ext h.symm)
                exact Finset.disjoint_left.mp (hP_ne_disj (hJge1 j hj) (hJge1 x.val x.prop) hval) hpP ((Fintype.mem_piFinset.mp hf_all) x)
            exact (Nat.coprime_primes (hP_prime j p hpP) (hP_prime x.val (f x) ((Fintype.mem_piFinset.mp hf_all) x))).mpr hne
          exact (KcChainPattern.prime_dvd_div_iff_of_coprime (hP_prime j p hpP) hcop ha_dvd).mpr hpn
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hpd⟩
          exact Finset.mem_filter.mpr ⟨hpP, dvd_trans hpd (Nat.div_dvd_of_dvd ha_dvd)⟩
        · intro hnsq hmem
          have hfdvd : f j' ∣ n / a := (Finset.mem_filter.mp hmem).2
          have h1 : f j' * a ∣ a * (n / a) := by
            rw [mul_comm (f j') a]
            exact Nat.mul_dvd_mul_left a hfdvd
          rw [Nat.mul_div_cancel' ha_dvd, ha_split] at h1
          have hsq : (f j') ^ 2 ∣ f j' * (f j' * ∏ x ∈ Finset.univ.erase j', f x) := by
            rw [sq, ← mul_assoc]
            exact dvd_mul_right _ _
          exact hnsq (dvd_trans hsq h1)
      refine ⟨hpsi_eq, ?_, ?_⟩
      · intro j hj
        obtain ⟨hsub1, _, hmem, _⟩ := hinside_filter j hj
        rw [homega_eq j n hn1, homega_eq j (n / a) hdiv_pos]
        have hc1 : (((P j).filter (fun p => p ∣ n)).erase (f ⟨j, hj⟩)).card ≤
            ((P j).filter (fun p => p ∣ n / a)).card := Finset.card_le_card hsub1
        have hc2 : (((P j).filter (fun p => p ∣ n)).erase (f ⟨j, hj⟩)).card + 1 =
            ((P j).filter (fun p => p ∣ n)).card := Finset.card_erase_add_one hmem
        omega
      · intro hsqfree j hj
        obtain ⟨hsub1, hsub2, hmem, hnotmem⟩ := hinside_filter j hj
        have hnsq : ¬ ((f ⟨j, hj⟩) ^ 2 ∣ n) := by
          apply hsqfree (f ⟨j, hj⟩)
          have hjB := Finset.mem_Icc.mp (hJsub hj)
          exact ⟨j, hjB.1, hjB.2, (Finset.mem_filter.mp hmem).1⟩
        have heq_set : (P j).filter (fun p => p ∣ n / a) =
            ((P j).filter (fun p => p ∣ n)).erase (f ⟨j, hj⟩) := by
          apply Finset.Subset.antisymm _ hsub1
          intro p hp
          refine Finset.mem_erase.mpr ⟨?_, hsub2 hp⟩
          intro hpeq
          subst hpeq
          exact hnotmem hnsq hp
        rw [homega_eq j (n / a) hdiv_pos, homega_eq j n hn1, heq_set]
        exact Finset.card_erase_add_one hmem
    have hFdiv_card : (F_div.card : ℝ) = ∏ j ∈ J, (omega j n : ℝ) := by
      have hnat : F_div.card = ∏ j ∈ J, omega j n := by
        dsimp only [F_div]
        rw [Fintype.card_piFinset]
        calc (∏ j : J, ((P j.val).filter (fun p => p ∣ n)).card)
            = ∏ j : J, omega j.val n := Finset.prod_congr rfl (fun j _ => (homega_eq j.val n hn1).symm)
          _ = ∏ j ∈ J, omega j n := Finset.prod_coe_sort J (fun j => omega j n)
      rw [← Nat.cast_prod, ← hnat]
    have hpsi_val : (∀ i ∈ ZJ J, omega i n = 0) → psiJ J n = 1 := by
      intro hZ
      dsimp only [psiJ]
      exact Finset.prod_eq_one (fun i hi => by rw [if_pos (hZ i hi)])
    have hpsi_zero : (∃ i ∈ ZJ J, omega i n ≠ 0) → psiJ J n = 0 := by
      rintro ⟨i, hi, hne⟩
      dsimp only [psiJ]
      exact Finset.prod_eq_zero hi (by rw [if_neg hne])
    refine ⟨hnonneg, ?_, ?_⟩
    · rw [hsum_eq]
      by_cases hPhi : PhiJ J n = 1
      · rw [hPhi, Nat.cast_one]
        obtain ⟨hJ1, hZ0⟩ := (hpart1 J hJ).mp hPhi
        have hterm_le : ∀ f ∈ F_div, gJ J (n / ∏ j : J, f j) ≤ ∏ j ∈ J, 1 / (omega j n : ℝ) := by
          intro f hf
          obtain ⟨hpsi_eq, homega_le, _⟩ := hterm_analysis f hf
          dsimp only [gJ]
          rw [hpsi_eq, hpsi_val hZ0, one_mul]
          apply Finset.prod_le_prod₀ (fun j _ => by positivity)
          intro j hj
          have hpos : (0 : ℝ) < (omega j n : ℝ) := by exact_mod_cast (show 0 < omega j n by have := hJ1 j hj; omega)
          have hleR : (omega j n : ℝ) ≤ (omega j (n / ∏ x : J, f x) : ℝ) + 1 := by
            exact_mod_cast homega_le j hj
          exact one_div_le_one_div_of_le hpos hleR
        have hprod_cancel : (∏ j ∈ J, (omega j n : ℝ)) * (∏ j ∈ J, 1 / (omega j n : ℝ)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one
          intro j hj
          have hne : (omega j n : ℝ) ≠ 0 := by exact_mod_cast (show omega j n ≠ 0 by have := hJ1 j hj; omega)
          field_simp [hne]
        calc ∑ f ∈ F_div, gJ J (n / ∏ j : J, f j)
            ≤ ∑ _f ∈ F_div, ∏ j ∈ J, 1 / (omega j n : ℝ) := Finset.sum_le_sum hterm_le
          _ = (F_div.card : ℝ) * ∏ j ∈ J, 1 / (omega j n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (∏ j ∈ J, (omega j n : ℝ)) * ∏ j ∈ J, 1 / (omega j n : ℝ) := by rw [hFdiv_card]
          _ = 1 := hprod_cancel
      · have hPhi0 : PhiJ J n = 0 := by
          dsimp only [PhiJ] at hPhi ⊢
          split_ifs at hPhi ⊢ <;> omega
        rw [hPhi0, Nat.cast_zero]
        have hnot : ¬ ((∀ j ∈ J, 1 ≤ omega j n) ∧ (∀ i ∈ ZJ J, omega i n = 0)) :=
          fun hc => hPhi ((hpart1 J hJ).mpr hc)
        by_cases hJ1 : ∀ j ∈ J, 1 ≤ omega j n
        · have hZne : ∃ i ∈ ZJ J, omega i n ≠ 0 := by
            by_contra hall
            push_neg at hall
            exact hnot ⟨hJ1, hall⟩
          have hzero : ∑ f ∈ F_div, gJ J (n / ∏ j : J, f j) = 0 := by
            apply Finset.sum_eq_zero
            intro f hf
            obtain ⟨hpsi_eq, _, _⟩ := hterm_analysis f hf
            dsimp only [gJ]
            rw [hpsi_eq, hpsi_zero hZne, zero_mul]
          rw [hzero]
        · push_neg at hJ1
          obtain ⟨j₀, hj₀J, hj₀0⟩ := hJ1
          have hemp : F_div = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro f hf
            have hmem := (Fintype.mem_piFinset.mp hf) ⟨j₀, hj₀J⟩
            have hpos : 0 < ((P j₀).filter (fun p => p ∣ n)).card := Finset.card_pos.mpr ⟨_, hmem⟩
            rw [← homega_eq j₀ n hn1] at hpos
            omega
          rw [hemp, Finset.sum_empty]
    · intro hsqfree
      rw [hsum_eq]
      by_cases hPhi : PhiJ J n = 1
      · rw [hPhi, Nat.cast_one]
        obtain ⟨hJ1, hZ0⟩ := (hpart1 J hJ).mp hPhi
        have hterm_eq : ∀ f ∈ F_div, gJ J (n / ∏ j : J, f j) = ∏ j ∈ J, 1 / (omega j n : ℝ) := by
          intro f hf
          obtain ⟨hpsi_eq, _, homega_eq'⟩ := hterm_analysis f hf
          dsimp only [gJ]
          rw [hpsi_eq, hpsi_val hZ0, one_mul]
          apply Finset.prod_congr rfl
          intro j hj
          have heqR : (omega j (n / ∏ x : J, f x) : ℝ) + 1 = (omega j n : ℝ) := by
            exact_mod_cast homega_eq' hsqfree j hj
          rw [heqR]
        have hprod_cancel : (∏ j ∈ J, (omega j n : ℝ)) * (∏ j ∈ J, 1 / (omega j n : ℝ)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one
          intro j hj
          have hne : (omega j n : ℝ) ≠ 0 := by exact_mod_cast (show omega j n ≠ 0 by have := hJ1 j hj; omega)
          field_simp [hne]
        calc ∑ f ∈ F_div, gJ J (n / ∏ j : J, f j)
            = ∑ _f ∈ F_div, ∏ j ∈ J, 1 / (omega j n : ℝ) := Finset.sum_congr rfl hterm_eq
          _ = (F_div.card : ℝ) * ∏ j ∈ J, 1 / (omega j n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (∏ j ∈ J, (omega j n : ℝ)) * ∏ j ∈ J, 1 / (omega j n : ℝ) := by rw [hFdiv_card]
          _ = 1 := hprod_cancel
      · have hPhi0 : PhiJ J n = 0 := by
          dsimp only [PhiJ] at hPhi ⊢
          split_ifs at hPhi ⊢ <;> omega
        rw [hPhi0, Nat.cast_zero]
        have hnot : ¬ ((∀ j ∈ J, 1 ≤ omega j n) ∧ (∀ i ∈ ZJ J, omega i n = 0)) :=
          fun hc => hPhi ((hpart1 J hJ).mpr hc)
        by_cases hJ1 : ∀ j ∈ J, 1 ≤ omega j n
        · have hZne : ∃ i ∈ ZJ J, omega i n ≠ 0 := by
            by_contra hall
            push_neg at hall
            exact hnot ⟨hJ1, hall⟩
          apply Finset.sum_eq_zero
          intro f hf
          obtain ⟨hpsi_eq, _, _⟩ := hterm_analysis f hf
          dsimp only [gJ]
          rw [hpsi_eq, hpsi_zero hZne, zero_mul]
        · push_neg at hJ1
          obtain ⟨j₀, hj₀J, hj₀0⟩ := hJ1
          have hemp : F_div = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro f hf
            have hmem := (Fintype.mem_piFinset.mp hf) ⟨j₀, hj₀J⟩
            have hpos : 0 < ((P j₀).filter (fun p => p ∣ n)).card := Finset.card_pos.mpr ⟨_, hmem⟩
            rw [← homega_eq j₀ n hn1] at hpos
            omega
          rw [hemp, Finset.sum_empty]
  have hpart3 : ((Hn n).card ≥ k ∧ ∀ i ∈ Hn n, ∀ j ∈ Hn n, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i) →
      (∀ i ∈ Finset.range k, gr n i ∈ Hn n) := by
    rintro ⟨hcard, hgap⟩
    exact KcChainPattern.part3_typical (Finset.filter_subset _ _) hcard hgap
  have hpart4 : (∑ J ∈ chains, ∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a)) ≤ 1 := by
    calc (∑ J ∈ chains, ∑ a ∈ (AJ J).filter (fun a => a ∣ n), gJ J (n / a))
        ≤ ∑ J ∈ chains, (PhiJ J n : ℝ) := Finset.sum_le_sum (fun J hJ => (hpart2 J hJ).2.1)
      _ ≤ 1 := by
        let Jstar : Finset ℕ := (Finset.range k).image (fun i => gr n i)
        by_cases hmem : Jstar ∈ chains
        · have hsingle : (∑ J ∈ chains, (PhiJ J n : ℝ)) = (PhiJ Jstar n : ℝ) := by
            apply Finset.sum_eq_single Jstar
            · intro J _ hJne
              dsimp only [PhiJ]
              rw [if_neg (fun hc => hJne hc.2.symm), Nat.cast_zero]
            · intro hnot; exact absurd hmem hnot
          rw [hsingle]
          dsimp only [PhiJ]
          split_ifs <;> norm_num
        · have hzero : (∑ J ∈ chains, (PhiJ J n : ℝ)) = 0 := by
            apply Finset.sum_eq_zero
            intro J hJ
            dsimp only [PhiJ]
            rw [if_neg (fun hc : (∀ i ∈ Finset.range k, gr n i ∈ Hn n) ∧ Jstar = J => hmem (hc.2 ▸ hJ)), Nat.cast_zero]
          rw [hzero]
          norm_num
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end
