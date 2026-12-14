import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.NonConcurrentGrids
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Additive.RuzsaBSG

namespace Conjectures.Goldbach.GreenTao2013

open Classical

/-! ### Helper 1: BSG extraction of ratio grids from Menelaus triples -/

/-- Any subset of a ratio grid is also a ratio grid. -/
lemma isRatioGrid_subset {n : ℕ} {l q1 q2 : RP2} {X Y : Finset RP2}
    (hX : IsRatioGrid n l q1 q2 X) (hsub : Y ⊆ X) : IsRatioGrid n l q1 q2 Y := by
  rcases hX with ⟨hq12, hq1l, hq2l, hXmem, ⟨sgn, hsgn, hXsgn⟩, hXdiff⟩
  refine ⟨hq12, hq1l, hq2l, fun y hy => hXmem y (hsub hy), ⟨sgn, hsgn, fun y hy => hXsgn y (hsub hy)⟩, ?_⟩
  have himg : Y.image (fun x => Real.log |projRatio q1 q2 x|) ⊆
      X.image (fun x => Real.log |projRatio q1 q2 x|) := Finset.image_subset_image hsub
  have hle := Finset.card_le_card (Finset.image₂_subset (f := (· - ·)) himg himg)
  exact (Nat.pow_le_pow_left hle 10).trans hXdiff

/-- For any point A and line l with incident A l, there exists Q on l distinct from A. -/
lemma exists_point_on_line_ne {l A : RP2} (hAl : incident A l) :
    ∃ Q : RP2, incident Q l ∧ Q ≠ A := by
  have hAA : ¬ incident A A := by
    rw [incident_iff_dot3_repV]
    intro h0; apply repV_ne_zero A
    dsimp only [dot3] at h0
    have h1 : (repV A).1 = 0 := by nlinarith only [h0]
    have h2 : (repV A).2.1 = 0 := by nlinarith only [h0]
    have h3 : (repV A).2.2 = 0 := by nlinarith only [h0]
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hlA : l ≠ A := fun h => hAA (h ▸ hAl)
  refine ⟨meet l A, incident_meet_left hlA, ?_⟩
  intro hEq
  have h := incident_meet_right hlA; rw [hEq] at h; exact hAA h

/-- Given 3 non-concurrent lines li, lj, lk and a dense bipartite graph Γ ⊆ Xi × Xj
    whose joins meet Xk ⊆ lk, BSG + Menelaus extracts large ratio grids Xi' ⊆ Xi and Xj' ⊆ Xj. -/
theorem bsg_extract_ratio_grids {n : ℕ} (hn : 0 < n)
    {li lj lk : RP2} (hij : li ≠ lj) (hjk : lj ≠ lk) (hki : lk ≠ li)
    (hnc : ¬ incident (meet li lj) lk)
    {Xi Xj Xk : Finset RP2} {Γ : Finset (RP2 × RP2)} {δ : ℝ}
    (hδ : 0 < δ)
    (hXi_card : Xi.card ≤ n) (hXj_card : Xj.card ≤ n) (hXk_card : Xk.card ≤ n)
    (hXi_mem : ∀ x ∈ Xi, incident x li ∧ x ≠ meet li lj ∧ x ≠ meet lk li)
    (hXj_mem : ∀ x ∈ Xj, incident x lj ∧ x ≠ meet li lj ∧ x ≠ meet lj lk)
    (hXk_mem : ∀ x ∈ Xk, incident x lk ∧ x ≠ meet lj lk ∧ x ≠ meet lk li)
    (hΓ_sub : Γ ⊆ Xi ×ˢ Xj)
    (hΓ_card : δ * (n : ℝ) ^ 2 ≤ Γ.card)
    (hΓ_coll : ∀ p ∈ Γ, ∃ xk ∈ Xk, incident xk (join p.1 p.2))
    (hδ_n : (1024 * (δ / 4)⁻¹ ^ 11) ^ 10 ≤ (n : ℝ)) :
    ∃ Xi' ⊆ Xi, ∃ Xj' ⊆ Xj,
      IsRatioGrid n li (meet li lj) (meet lk li) Xi' ∧
      IsRatioGrid n lj (meet li lj) (meet lj lk) Xj' ∧
      (1 / 64 : ℝ) * δ ^ 2 * n ≤ Xi'.card ∧
      (1 / 64 : ℝ) * δ ^ 2 * n ≤ Xj'.card := by
  set A := meet li lj
  set B := meet lj lk
  set C := meet lk li
  have hAB : A ≠ B := fun h => hnc (by rw [h]; exact incident_meet_right hjk)
  have hAC : A ≠ C := fun h => hnc (by rw [h]; exact incident_meet_left hki)
  -- Split Γ into 4 sign classes by signs of projRatio A C p.1 and projRatio A B p.2
  let Γpp := Γ.filter (fun p => 0 < projRatio A C p.1 ∧ 0 < projRatio A B p.2)
  let Γpm := Γ.filter (fun p => 0 < projRatio A C p.1 ∧ projRatio A B p.2 < 0)
  let Γmp := Γ.filter (fun p => projRatio A C p.1 < 0 ∧ 0 < projRatio A B p.2)
  let Γmm := Γ.filter (fun p => projRatio A C p.1 < 0 ∧ projRatio A B p.2 < 0)
  have hΓ_cov : Γ ⊆ Γpp ∪ Γpm ∪ Γmp ∪ Γmm := by
    intro p hp
    have hp1 := (Finset.mem_product.mp (hΓ_sub hp)).1
    have hp2 := (Finset.mem_product.mp (hΓ_sub hp)).2
    have h1ne := (projRatio_spec hAC (incident_meet_left hij) (incident_meet_right hki)
      (hXi_mem p.1 hp1).1 (hXi_mem p.1 hp1).2.1 (hXi_mem p.1 hp1).2.2).1
    have h2ne := (projRatio_spec hAB (incident_meet_right hij) (incident_meet_left hjk)
      (hXj_mem p.2 hp2).1 (hXj_mem p.2 hp2).2.1 (hXj_mem p.2 hp2).2.2).1
    simp only [Finset.mem_union, Finset.mem_filter, Γpp, Γpm, Γmp, Γmm]
    rcases lt_or_gt_of_ne h1ne with h1 | h1 <;> rcases lt_or_gt_of_ne h2ne with h2 | h2
    · right; exact ⟨hp, h1, h2⟩
    · left; right; exact ⟨hp, h1, h2⟩
    · left; left; right; exact ⟨hp, h1, h2⟩
    · left; left; left; exact ⟨hp, h1, h2⟩
  have hsum4 : Γ.card ≤ Γpp.card + Γpm.card + Γmp.card + Γmm.card := by
    have h1 := Finset.card_le_card hΓ_cov
    have h2 := Finset.card_union_le (Γpp ∪ Γpm ∪ Γmp) Γmm
    have h3 := Finset.card_union_le (Γpp ∪ Γpm) Γmp
    have h4 := Finset.card_union_le Γpp Γpm
    omega
  -- Extract a sign pair (si, sj) ∈ {±1}^2 with at least |Γ|/4 pairs
  have hex_sgn : ∃ si sj : ℝ, (si = 1 ∨ si = -1) ∧ (sj = 1 ∨ sj = -1) ∧
      (δ / 4) * (n : ℝ) ^ 2 ≤
        ((Γ.filter (fun p => 0 < si * projRatio A C p.1 ∧ 0 < sj * projRatio A B p.2)).card : ℝ) := by
    have hsum4R : (Γ.card : ℝ) ≤ Γpp.card + Γpm.card + Γmp.card + Γmm.card := by exact_mod_cast hsum4
    by_cases h1 : (δ / 4) * (n : ℝ) ^ 2 ≤ Γpp.card
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      convert h1 using 2; congr 1; ext p; simp [Γpp]
    by_cases h2 : (δ / 4) * (n : ℝ) ^ 2 ≤ Γpm.card
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      convert h2 using 2; congr 1; ext p; simp [Γpm]
    by_cases h3 : (δ / 4) * (n : ℝ) ^ 2 ≤ Γmp.card
    · refine ⟨-1, 1, Or.inr rfl, Or.inl rfl, ?_⟩
      convert h3 using 2; congr 1; ext p; simp [Γmp]
    · refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, ?_⟩
      have h4 : (δ / 4) * (n : ℝ) ^ 2 ≤ Γmm.card := by linarith
      convert h4 using 2; congr 1; ext p; simp [Γmm]
  obtain ⟨si, sj, hsi, hsj, hΓs_card⟩ := hex_sgn
  let Xi_s := Xi.filter (fun x => 0 < si * projRatio A C x)
  let Xj_s := Xj.filter (fun x => 0 < sj * projRatio A B x)
  let Γ_s := Γ.filter (fun p => 0 < si * projRatio A C p.1 ∧ 0 < sj * projRatio A B p.2)
  let fi : RP2 → ℝ := fun x => Real.log |projRatio A C x|
  let fj : RP2 → ℝ := fun x => -Real.log |projRatio A B x|
  have hfi_inj : Set.InjOn fi (Xi_s : Set RP2) := by
    intro x1 hx1 x2 hx2 heq
    have hx1X := (Finset.mem_filter.mp hx1).1; have hx2X := (Finset.mem_filter.mp hx2).1
    have h1p := (Finset.mem_filter.mp hx1).2; have h2p := (Finset.mem_filter.mp hx2).2
    have h1abs : |projRatio A C x1| = si * projRatio A C x1 := by
      rcases hsi with rfl | rfl
      · rw [one_mul] at h1p ⊢; exact abs_of_pos h1p
      · rw [abs_of_neg (by linarith only [h1p])]; ring
    have h2abs : |projRatio A C x2| = si * projRatio A C x2 := by
      rcases hsi with rfl | rfl
      · rw [one_mul] at h2p ⊢; exact abs_of_pos h2p
      · rw [abs_of_neg (by linarith only [h2p])]; ring
    have habs_eq : |projRatio A C x1| = |projRatio A C x2| := by
      have hexp := congrArg Real.exp heq
      dsimp only [fi] at hexp
      rwa [Real.exp_log (by rw [h1abs]; exact h1p), Real.exp_log (by rw [h2abs]; exact h2p)] at hexp
    rw [h1abs, h2abs] at habs_eq
    have hsi_ne : si ≠ 0 := by rcases hsi with rfl | rfl <;> norm_num
    exact projRatio_inj hAC (incident_meet_left hij) (incident_meet_right hki)
      (hXi_mem x1 hx1X).1 (hXi_mem x2 hx2X).1 (hXi_mem x1 hx1X).2.1 (hXi_mem x1 hx1X).2.2
      (hXi_mem x2 hx2X).2.1 (hXi_mem x2 hx2X).2.2 (mul_left_cancel₀ hsi_ne habs_eq)
  have hfj_inj : Set.InjOn fj (Xj_s : Set RP2) := by
    intro x1 hx1 x2 hx2 heq
    have hx1X := (Finset.mem_filter.mp hx1).1; have hx2X := (Finset.mem_filter.mp hx2).1
    have h1p := (Finset.mem_filter.mp hx1).2; have h2p := (Finset.mem_filter.mp hx2).2
    have h1abs : |projRatio A B x1| = sj * projRatio A B x1 := by
      rcases hsj with rfl | rfl
      · rw [one_mul] at h1p ⊢; exact abs_of_pos h1p
      · rw [abs_of_neg (by linarith only [h1p])]; ring
    have h2abs : |projRatio A B x2| = sj * projRatio A B x2 := by
      rcases hsj with rfl | rfl
      · rw [one_mul] at h2p ⊢; exact abs_of_pos h2p
      · rw [abs_of_neg (by linarith only [h2p])]; ring
    have heq' : Real.log |projRatio A B x1| = Real.log |projRatio A B x2| := by
      dsimp only [fj] at heq; linarith only [heq]
    have habs_eq : |projRatio A B x1| = |projRatio A B x2| := by
      have hexp := congrArg Real.exp heq'
      rwa [Real.exp_log (by rw [h1abs]; exact h1p), Real.exp_log (by rw [h2abs]; exact h2p)] at hexp
    rw [h1abs, h2abs] at habs_eq
    have hsj_ne : sj ≠ 0 := by rcases hsj with rfl | rfl <;> norm_num
    exact projRatio_inj hAB (incident_meet_right hij) (incident_meet_left hjk)
      (hXj_mem x1 hx1X).1 (hXj_mem x2 hx2X).1 (hXj_mem x1 hx1X).2.1 (hXj_mem x1 hx1X).2.2
      (hXj_mem x2 hx2X).2.1 (hXj_mem x2 hx2X).2.2 (mul_left_cancel₀ hsj_ne habs_eq)
  let Aset := Xi_s.image fi
  let Bset := Xj_s.image fj
  let Γlog := Γ_s.image (fun p => (fi p.1, fj p.2))
  have hΓs_sub_prod : Γ_s ⊆ Xi_s ×ˢ Xj_s := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpΓ, h1, h2⟩
    rcases Finset.mem_product.mp (hΓ_sub hpΓ) with ⟨hp1, hp2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩
  have hΓlog_card : Γlog.card = Γ_s.card := by
    refine Finset.card_image_of_injOn ?_
    intro p1 hp1 p2 hp2 heq
    have h1 := Finset.mem_product.mp (hΓs_sub_prod hp1)
    have h2 := Finset.mem_product.mp (hΓs_sub_prod hp2)
    have heq1 : fi p1.1 = fi p2.1 := congrArg Prod.fst heq
    have heq2 : fj p1.2 = fj p2.2 := congrArg Prod.snd heq
    exact Prod.ext (hfi_inj h1.1 h2.1 heq1) (hfj_inj h1.2 h2.2 heq2)
  have hΓlog_sub : Γlog ⊆ Aset ×ˢ Bset := by
    intro uv huv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huv
    have hp' := Finset.mem_product.mp (hΓs_sub_prod hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem fi hp'.1, Finset.mem_image_of_mem fj hp'.2⟩
  have hS_le : (Γlog.image (fun uv => uv.1 + uv.2)).card ≤ n := by
    have hsub : Γlog.image (fun uv => uv.1 + uv.2) ⊆ Xk.image (fun xk => Real.log |projRatio B C xk|) := by
      intro s hs
      obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huv
      have hpΓ : p ∈ Γ := (Finset.mem_filter.mp hp).1
      obtain ⟨xk, hxk, hcoll⟩ := hΓ_coll p hpΓ
      have hp1 := (Finset.mem_product.mp (hΓ_sub hpΓ)).1
      have hp2 := (Finset.mem_product.mp (hΓ_sub hpΓ)).2
      have hmen := menelaus_projRatio hij hjk hki hnc
        (hXi_mem p.1 hp1).1 (hXj_mem p.2 hp2).1 (hXk_mem xk hxk).1
        (hXi_mem p.1 hp1).2.1 (hXi_mem p.1 hp1).2.2
        (hXj_mem p.2 hp2).2.1 (hXj_mem p.2 hp2).2.2
        (hXk_mem xk hxk).2.1 (hXk_mem xk hxk).2.2 hcoll
      have h1ne := (projRatio_spec hAC (incident_meet_left hij) (incident_meet_right hki)
        (hXi_mem p.1 hp1).1 (hXi_mem p.1 hp1).2.1 (hXi_mem p.1 hp1).2.2).1
      have h2ne := (projRatio_spec hAB (incident_meet_right hij) (incident_meet_left hjk)
        (hXj_mem p.2 hp2).1 (hXj_mem p.2 hp2).2.1 (hXj_mem p.2 hp2).2.2).1
      refine Finset.mem_image.mpr ⟨xk, hxk, ?_⟩
      rw [hmen, abs_div, abs_neg, Real.log_div (abs_ne_zero.mpr h1ne) (abs_ne_zero.mpr h2ne)]
      dsimp only [fi, fj]; ring
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hXk_card)
  have hA_le : Aset.card ≤ n := Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hXi_card)
  have hB_le : Bset.card ≤ n := Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hXj_card)
  obtain ⟨A', hA'sub, B', hB'sub, hA'card, hB'card, hA'diff, hB'diff⟩ :=
    Additive.balog_szemeredi_gowers_cor hn (by linarith : 0 < δ / 4) hA_le hB_le hΓlog_sub
      (by rw [hΓlog_card]; exact hΓs_card) hS_le
  let Xi' := Xi_s.filter (fun x => fi x ∈ A')
  let Xj' := Xj_s.filter (fun x => fj x ∈ B')
  have hXi'_img : Xi'.image fi = A' := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Xi']
    constructor
    · rintro ⟨x, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hA'sub hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hXj'_img : Xj'.image fj = B' := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Xj']
    constructor
    · rintro ⟨x, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hB'sub hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hXi'_card : Xi'.card = A'.card := by
    rw [← hXi'_img]; exact (Finset.card_image_of_injOn (hfi_inj.mono (Finset.filter_subset _ _))).symm
  have hXj'_card : Xj'.card = B'.card := by
    rw [← hXj'_img]; exact (Finset.card_image_of_injOn (hfj_inj.mono (Finset.filter_subset _ _))).symm
  have hpow_le : ∀ d : ℕ, (d : ℝ) ≤ 1024 * (δ / 4)⁻¹ ^ 11 * n → d ^ 10 ≤ n ^ 11 := by
    intro d hd
    have h10 : ((d : ℝ)) ^ 10 ≤ (1024 * (δ / 4)⁻¹ ^ 11 * n) ^ 10 :=
      pow_le_pow_left₀ (Nat.cast_nonneg d) hd 10
    have h2 : (1024 * (δ / 4)⁻¹ ^ 11 * n) ^ 10 = (1024 * (δ / 4)⁻¹ ^ 11) ^ 10 * (n : ℝ) ^ 10 := by ring
    have h3 : (1024 * (δ / 4)⁻¹ ^ 11) ^ 10 * (n : ℝ) ^ 10 ≤ (n : ℝ) * (n : ℝ) ^ 10 :=
      mul_le_mul_of_nonneg_right hδ_n (by positivity)
    have h4 : (n : ℝ) * (n : ℝ) ^ 10 = (n : ℝ) ^ 11 := by ring
    have hfin : ((d : ℝ)) ^ 10 ≤ (n : ℝ) ^ 11 := h10.trans (h2 ▸ h3.trans (le_of_eq h4))
    exact_mod_cast hfin
  have hXj'_diff_eq : Finset.image₂ (· - ·) (Xj'.image (fun x => Real.log |projRatio A B x|))
      (Xj'.image (fun x => Real.log |projRatio A B x|)) = Finset.image₂ (· - ·) B' B' := by
    rw [← hXj'_img]
    ext w; simp only [Finset.mem_image₂, Finset.mem_image, fj]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨-Real.log |projRatio A B v|, ⟨v, hv, rfl⟩, -Real.log |projRatio A B u|, ⟨u, hu, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨Real.log |projRatio A B v|, ⟨v, hv, rfl⟩, Real.log |projRatio A B u|, ⟨u, hu, rfl⟩, by ring⟩
  refine ⟨Xi', (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
          Xj', (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_, ?_, ?_⟩
  · refine ⟨hAC, incident_meet_left hij, incident_meet_right hki,
      fun x hx => hXi_mem x ((Finset.filter_subset _ _) ((Finset.filter_subset _ _) hx)),
      ⟨si, hsi, fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩, ?_⟩
    change (Finset.image₂ (· - ·) (Xi'.image fi) (Xi'.image fi)).card ^ 10 ≤ n ^ 11
    rw [hXi'_img]; exact hpow_le _ hA'diff
  · refine ⟨hAB, incident_meet_right hij, incident_meet_left hjk,
      fun x hx => hXj_mem x ((Finset.filter_subset _ _) ((Finset.filter_subset _ _) hx)),
      ⟨sj, hsj, fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩, ?_⟩
    rw [hXj'_diff_eq]; exact hpow_le _ hB'diff
  · rw [hXi'_card]; linarith
  · rw [hXj'_card]; linarith

/-! ### Helper 2: Fact 1 of Lemma 6.12 (Concurrent third line bound) -/

set_option maxRecDepth 2000 in
/-- If li, lj, lk are 3 distinct lines all through A = meet li lj, and Xi is a multi-grid on li \ {A},
    then the number of pairs (xi, xj) ∈ Xi × Xj whose join meets Xk ⊆ lk \ {A} is < δ * n^2
    whenever δ is not too small relative to n. -/
theorem concurrent_triple_pair_bound {n : ℕ} (hn : 1 ≤ n)
    {li lj lk q1 q2 : RP2} (hij : li ≠ lj) (hjk : lj ≠ lk) (hki : lk ≠ li)
    (hconc : incident (meet li lj) lk)
    {Xi Xj Xk : Finset RP2} {Γ : Finset (RP2 × RP2)} {δ : ℝ}
    (hδ : 0 < δ)
    (hXi_grid : IsMultiGrid n li q1 q2 Xi)
    (hXi_card : Xi.card ≤ n) (hXj_card : Xj.card ≤ n) (hXk_card : Xk.card ≤ n)
    (hXi_mem : ∀ x ∈ Xi, incident x li ∧ x ≠ meet li lj)
    (hXj_mem : ∀ x ∈ Xj, incident x lj ∧ x ≠ meet li lj)
    (hXk_mem : ∀ x ∈ Xk, incident x lk ∧ x ≠ meet li lj)
    (hΓ_sub : Γ ⊆ Xi ×ˢ Xj)
    (hΓ_coll : ∀ p ∈ Γ, ∃ xk ∈ Xk, incident xk (join p.1 p.2))
    (hδ_n1 : (1024 * (δ / 2)⁻¹ ^ 11) ^ 10 ≤ (n : ℝ))
    (hδ_n2 : 4 ≤ δ * (n : ℝ))
    (hδ_n3 : (70 : ℝ) ^ 210 * (n : ℝ) ^ 205 < ((1 / 16 : ℝ) * δ ^ 2 * (n : ℝ)) ^ 210) :
    (Γ.card : ℝ) < δ * (n : ℝ) ^ 2 := by
  by_contra hge
  push Not at hge
  set A := meet li lj
  obtain ⟨Qi, hQi_li, hQi_neA⟩ := exists_point_on_line_ne (incident_meet_left hij)
  obtain ⟨Qj, hQj_lj, hQj_neA⟩ := exists_point_on_line_ne (incident_meet_right hij)
  -- Remove pairs involving Qi or Qj (at most 2*n pairs <= (δ/2)*n^2 since 4 ≤ δ*n)
  let Γ' := Γ.filter (fun p => p.1 ≠ Qi ∧ p.2 ≠ Qj)
  have hΓ'_card : (δ / 2) * (n : ℝ) ^ 2 ≤ Γ'.card := by
    have hbad : (Γ.filter (fun p => ¬ (p.1 ≠ Qi ∧ p.2 ≠ Qj))).card ≤ 2 * n := by
      have hsub : Γ.filter (fun p => ¬ (p.1 ≠ Qi ∧ p.2 ≠ Qj)) ⊆
          ({Qi} ×ˢ Xj) ∪ (Xi ×ˢ {Qj}) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpΓ, hnot⟩
        rcases Finset.mem_product.mp (hΓ_sub hpΓ) with ⟨hp1, hp2⟩
        by_cases h1 : p.1 = Qi
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨by simp [h1], hp2⟩)
        · have h2 : p.2 = Qj := by by_contra h2; exact hnot ⟨h1, h2⟩
          exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hp1, by simp [h2]⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one] at hle
      omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := Γ) (fun p => p.1 ≠ Qi ∧ p.2 ≠ Qj)
    have hsplitR : (Γ'.card : ℝ) + ((Γ.filter (fun p => ¬ (p.1 ≠ Qi ∧ p.2 ≠ Qj))).card : ℝ) = Γ.card := by
      exact_mod_cast hsplit
    have hbadR : ((Γ.filter (fun p => ¬ (p.1 ≠ Qi ∧ p.2 ≠ Qj))).card : ℝ) ≤ 2 * n := by exact_mod_cast hbad
    have h2n : 2 * (n : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by nlinarith only [hδ_n2, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    linarith only [hge, hsplitR, hbadR, h2n]
  have hA_ki : A = meet lk li := meet_unique hki hconc (incident_meet_left hij)
  have hA_jk : A = meet lj lk := meet_unique hjk (incident_meet_right hij) hconc
  have hQi_not_lk : ¬ incident Qi lk := by
    intro h; exact hQi_neA ((meet_unique hki h hQi_li).trans hA_ki.symm)
  have hQj_not_lk : ¬ incident Qj lk := by
    intro h; exact hQj_neA ((meet_unique hjk hQj_lj h).trans hA_jk.symm)
  have hQi_not_lj : ¬ incident Qi lj := by
    intro h; exact hQi_neA (meet_unique hij hQi_li h)
  let α := dot3 (repV Qi) (repV lk)
  let β := dot3 (repV Qj) (repV lk)
  have hα : α ≠ 0 := fun h => hQi_not_lk ((incident_iff_dot3_repV Qi lk).mpr h)
  have hβ : β ≠ 0 := fun h => hQj_not_lk ((incident_iff_dot3_repV Qj lk).mpr h)
  let wk : Vec3 := vadd (smul3 β (repV Qi)) (smul3 (-α) (repV Qj))
  have hwk_ne : wk ≠ (0, 0, 0) := by
    intro h0
    have hdot : dot3 wk (repV lj) = β * dot3 (repV Qi) (repV lj) := by
      have hQj_dot : dot3 (repV Qj) (repV lj) = 0 := (incident_iff_dot3_repV Qj lj).mp hQj_lj
      have hexp : dot3 wk (repV lj) = β * dot3 (repV Qi) (repV lj) + (-α) * dot3 (repV Qj) (repV lj) := by
        dsimp only [wk, dot3, vadd, smul3]; ring
      rw [hexp, hQj_dot, mul_zero, add_zero]
    rw [h0] at hdot
    have h0dot : dot3 (0, 0, 0) (repV lj) = 0 := by simp [dot3]
    rw [h0dot] at hdot
    have hQi_dot : dot3 (repV Qi) (repV lj) ≠ 0 := fun h => hQi_not_lj ((incident_iff_dot3_repV Qi lj).mpr h)
    exact mul_ne_zero hβ hQi_dot hdot.symm
  let Qk : RP2 := mkRP2 wk hwk_ne
  have hQk_lk : incident Qk lk := by
    rw [← mkRP2_repV lk]; dsimp only [Qk]; rw [incident_mkRP2]
    have hdot : dot3 wk (repV lk) = β * α + (-α) * β := by dsimp only [wk, α, β, dot3, vadd, smul3]; ring
    rw [hdot]; ring
  have hQk_neA : Qk ≠ A := by
    intro hEq
    have hQk_lj : incident Qk lj := hEq ▸ incident_meet_right hij
    rw [← mkRP2_repV lj] at hQk_lj; dsimp only [Qk] at hQk_lj; rw [incident_mkRP2] at hQk_lj
    have hQj_dot : dot3 (repV Qj) (repV lj) = 0 := (incident_iff_dot3_repV Qj lj).mp hQj_lj
    have hexp : dot3 wk (repV lj) = β * dot3 (repV Qi) (repV lj) + (-α) * dot3 (repV Qj) (repV lj) := by
      dsimp only [wk, dot3, vadd, smul3]; ring
    rw [hexp, hQj_dot, mul_zero, add_zero] at hQk_lj
    have hQi_dot : dot3 (repV Qi) (repV lj) ≠ 0 := fun h => hQi_not_lj ((incident_iff_dot3_repV Qi lj).mpr h)
    exact mul_ne_zero hβ hQi_dot hQk_lj
  -- Map Xi \ {Qi} via gi(x) = β / projRatio A Qi x, Xj \ {Qj} via gj(x) = -α / projRatio A Qj x
  let Xi0 := Xi.filter (· ≠ Qi)
  let Xj0 := Xj.filter (· ≠ Qj)
  let gi : RP2 → ℝ := fun x => β / projRatio A Qi x
  let gj : RP2 → ℝ := fun x => -α / projRatio A Qj x
  have hgi_inj : Set.InjOn gi (Xi0 : Set RP2) := by
    intro x1 hx1 x2 hx2 heq
    have hx1X := (Finset.mem_filter.mp hx1).1; have hx1Q := (Finset.mem_filter.mp hx1).2
    have hx2X := (Finset.mem_filter.mp hx2).1; have hx2Q := (Finset.mem_filter.mp hx2).2
    have h1 := (projRatio_spec hQi_neA.symm (incident_meet_left hij) hQi_li (hXi_mem x1 hx1X).1 (hXi_mem x1 hx1X).2 hx1Q).1
    have h2 := (projRatio_spec hQi_neA.symm (incident_meet_left hij) hQi_li (hXi_mem x2 hx2X).1 (hXi_mem x2 hx2X).2 hx2Q).1
    have hpr : projRatio A Qi x1 = projRatio A Qi x2 := by
      dsimp only [gi] at heq
      have hmul := congrArg (· * (projRatio A Qi x1 * projRatio A Qi x2)) heq
      rw [← mul_assoc, div_mul_cancel₀ _ h1, mul_comm (projRatio A Qi x1), ← mul_assoc, div_mul_cancel₀ _ h2] at hmul
      exact (mul_left_cancel₀ hβ hmul).symm
    exact projRatio_inj hQi_neA.symm (incident_meet_left hij) hQi_li
      (hXi_mem x1 hx1X).1 (hXi_mem x2 hx2X).1 (hXi_mem x1 hx1X).2 hx1Q (hXi_mem x2 hx2X).2 hx2Q hpr
  have hgj_inj : Set.InjOn gj (Xj0 : Set RP2) := by
    intro x1 hx1 x2 hx2 heq
    have hx1X := (Finset.mem_filter.mp hx1).1; have hx1Q := (Finset.mem_filter.mp hx1).2
    have hx2X := (Finset.mem_filter.mp hx2).1; have hx2Q := (Finset.mem_filter.mp hx2).2
    have h1 := (projRatio_spec hQj_neA.symm (incident_meet_right hij) hQj_lj (hXj_mem x1 hx1X).1 (hXj_mem x1 hx1X).2 hx1Q).1
    have h2 := (projRatio_spec hQj_neA.symm (incident_meet_right hij) hQj_lj (hXj_mem x2 hx2X).1 (hXj_mem x2 hx2X).2 hx2Q).1
    have hpr : projRatio A Qj x1 = projRatio A Qj x2 := by
      dsimp only [gj] at heq
      have hmul := congrArg (· * (projRatio A Qj x1 * projRatio A Qj x2)) heq
      rw [← mul_assoc, div_mul_cancel₀ _ h1, mul_comm (projRatio A Qj x1), ← mul_assoc, div_mul_cancel₀ _ h2] at hmul
      exact (mul_left_cancel₀ (neg_ne_zero.mpr hα) hmul).symm
    exact projRatio_inj hQj_neA.symm (incident_meet_right hij) hQj_lj
      (hXj_mem x1 hx1X).1 (hXj_mem x2 hx2X).1 (hXj_mem x1 hx1X).2 hx1Q (hXj_mem x2 hx2X).2 hx2Q hpr
  -- Key identity: for (xi, xj) ∈ Γ' with xk ∈ Xk on join xi xj, gi xi + gj xj is determined by xk!
  obtain ⟨ck, hck_ne, hck_eq⟩ := (mkRP2_eq_iff hwk_ne (repV_ne_zero Qk)).mp (mkRP2_repV Qk).symm
  -- Wait: mkRP2_repV Qk says mkRP2 (repV Qk) = Qk = mkRP2 wk, so repV Qk = smul3 ck wk!
  have hsum_det : ∀ p ∈ Γ', ∃ xk ∈ Xk,
      gi p.1 + gj p.2 = ck⁻¹ * projRatio Qk A xk := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpΓ, hp1Q, hp2Q⟩
    obtain ⟨xk, hxk, hcoll⟩ := hΓ_coll p hpΓ
    refine ⟨xk, hxk, ?_⟩
    have hp1X := (Finset.mem_product.mp (hΓ_sub hpΓ)).1
    have hp2X := (Finset.mem_product.mp (hΓ_sub hpΓ)).2
    obtain ⟨hu, ci, hci, hrepi⟩ := projRatio_spec hQi_neA.symm (incident_meet_left hij) hQi_li
      (hXi_mem p.1 hp1X).1 (hXi_mem p.1 hp1X).2 hp1Q
    obtain ⟨hv, cj, hcj, hrepj⟩ := projRatio_spec hQj_neA.symm (incident_meet_right hij) hQj_lj
      (hXj_mem p.2 hp2X).1 (hXj_mem p.2 hp2X).2 hp2Q
    change projRatio A Qi p.1 ≠ 0 at hu
    change projRatio A Qj p.2 ≠ 0 at hv
    change repV p.1 = smul3 ci (vadd (repV A) (smul3 (projRatio A Qi p.1) (repV Qi))) at hrepi
    change repV p.2 = smul3 cj (vadd (repV A) (smul3 (projRatio A Qj p.2) (repV Qj))) at hrepj
    -- w := (gi p.1 + gj p.2) • repV A + wk lies on BOTH lk and join p.1 p.2
    let w : Vec3 := vadd (smul3 (gi p.1 + gj p.2) (repV A)) wk
    have hw_ne : w ≠ (0, 0, 0) := by
      intro h0
      have hdot : dot3 w (repV lj) = dot3 wk (repV lj) := by
        have hA_dot : dot3 (repV A) (repV lj) = 0 := (incident_iff_dot3_repV A lj).mp (incident_meet_right hij)
        have hexp : dot3 w (repV lj) = (gi p.1 + gj p.2) * dot3 (repV A) (repV lj) + dot3 wk (repV lj) := by
          dsimp only [w, dot3, vadd, smul3]; ring
        rw [hexp, hA_dot, mul_zero, zero_add]
      rw [h0] at hdot
      have h0dot : dot3 (0, 0, 0) (repV lj) = 0 := by simp [dot3]
      rw [h0dot] at hdot
      have hQj_dot : dot3 (repV Qj) (repV lj) = 0 := (incident_iff_dot3_repV Qj lj).mp hQj_lj
      have hexp2 : dot3 wk (repV lj) = β * dot3 (repV Qi) (repV lj) + (-α) * dot3 (repV Qj) (repV lj) := by
        dsimp only [wk, dot3, vadd, smul3]; ring
      rw [hexp2, hQj_dot, mul_zero, add_zero] at hdot
      have hQi_dot : dot3 (repV Qi) (repV lj) ≠ 0 := fun h => hQi_not_lj ((incident_iff_dot3_repV Qi lj).mpr h)
      exact mul_ne_zero hβ hQi_dot hdot.symm
    have hw_lin : w = vadd (smul3 (gi p.1 / ci) (repV p.1)) (smul3 (gj p.2 / cj) (repV p.2)) := by
      rw [hrepi, hrepj]
      dsimp only [w, wk, gi, gj, vadd, smul3]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (field_simp [hu, hv, hci, hcj]; ring)
    have hw_lk : incident (mkRP2 w hw_ne) lk := by
      rw [← mkRP2_repV lk, incident_mkRP2]
      have hA_dot : dot3 (repV A) (repV lk) = 0 := (incident_iff_dot3_repV A lk).mp hconc
      have hwk_dot : dot3 wk (repV lk) = 0 := by
        have : dot3 wk (repV lk) = β * α + (-α) * β := by dsimp only [wk, α, β, dot3, vadd, smul3]; ring
        rw [this]; ring
      have hexp : dot3 w (repV lk) = (gi p.1 + gj p.2) * dot3 (repV A) (repV lk) + dot3 wk (repV lk) := by
        dsimp only [w, dot3, vadd, smul3]; ring
      rw [hexp, hA_dot, hwk_dot]; ring
    have hp12_ne : p.1 ≠ p.2 := fun h => (hXi_mem p.1 hp1X).2 (meet_unique hij (hXi_mem p.1 hp1X).1 (h ▸ (hXj_mem p.2 hp2X).1))
    have hw_join : incident (mkRP2 w hw_ne) (join p.1 p.2) := by
      have hcr_ne : cross3 (repV p.1) (repV p.2) ≠ (0, 0, 0) := by
        intro hc0; apply hp12_ne
        rw [← mkRP2_repV p.1, ← mkRP2_repV p.2, mkRP2_eq_iff]
        exact (cross3_eq_zero_iff (repV_ne_zero p.1) (repV_ne_zero p.2)).mp hc0
      conv_rhs => rw [← mkRP2_repV p.1, ← mkRP2_repV p.2, join_mkRP2 (repV_ne_zero p.1) (repV_ne_zero p.2) hcr_ne]
      rw [incident_mkRP2, hw_lin]
      dsimp only [dot3, cross3, vadd, smul3]; ring
    have hjoin_ne_lk : join p.1 p.2 ≠ lk := by
      intro hEq
      have hp1_lk : incident p.1 lk := hEq ▸ incident_join_left hp12_ne
      exact (hXi_mem p.1 hp1X).2 ((meet_unique hki hp1_lk (hXi_mem p.1 hp1X).1).trans hA_ki.symm)
    have hxk_eq : xk = mkRP2 w hw_ne :=
      meet_unique hjoin_ne_lk hcoll (hXk_mem xk hxk).1 |>.trans
        (meet_unique hjoin_ne_lk hw_join hw_lk).symm
    -- Now compute projRatio Qk A xk from hxk_eq and repV Qk = smul3 ck wk
    obtain ⟨lam, hlam_ne, hlam_eq⟩ := (mkRP2_eq_iff hw_ne (repV_ne_zero xk)).mp (hxk_eq ▸ (mkRP2_repV xk).symm)
    -- Wait: hlam_eq : repV xk = smul3 lam w = smul3 (lam / ck) (repV Qk) + smul3 (lam * (gi p.1 + gj p.2)) (repV A)
    have hlin_xk : repV xk = vadd (smul3 (lam / ck) (repV Qk)) (smul3 (lam * (gi p.1 + gj p.2)) (repV A)) := by
      rw [hlam_eq, hck_eq]
      dsimp only [w, vadd, smul3]
      have hc : lam / ck * ck = lam := div_mul_cancel₀ lam hck_ne
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        · simp only [← mul_assoc, hc]; ring
    rw [projRatio_eq_of_lincomb hQk_neA hlin_xk]
    field_simp [hlam_ne, hck_ne]
  -- Now apply BSG to Γadd := Γ'.image (fun p => (gi p.1, gj p.2))
  let Aset := Xi0.image gi
  let Bset := Xj0.image gj
  let Γadd := Γ'.image (fun p => (gi p.1, gj p.2))
  have hΓ'_sub : Γ' ⊆ Xi0 ×ˢ Xj0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpΓ, h1, h2⟩
    rcases Finset.mem_product.mp (hΓ_sub hpΓ) with ⟨hp1, hp2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩
  have hΓadd_card : Γadd.card = Γ'.card := by
    refine Finset.card_image_of_injOn ?_
    intro p1 hp1 p2 hp2 heq
    have h1 := Finset.mem_product.mp (hΓ'_sub hp1)
    have h2 := Finset.mem_product.mp (hΓ'_sub hp2)
    exact Prod.ext (hgi_inj h1.1 h2.1 (congrArg Prod.fst heq))
      (hgj_inj h1.2 h2.2 (congrArg Prod.snd heq))
  have hΓadd_sub : Γadd ⊆ Aset ×ˢ Bset := by
    intro uv huv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huv
    have hp' := Finset.mem_product.mp (hΓ'_sub hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem gi hp'.1, Finset.mem_image_of_mem gj hp'.2⟩
  have hS_le : (Γadd.image (fun uv => uv.1 + uv.2)).card ≤ n := by
    have hsub : Γadd.image (fun uv => uv.1 + uv.2) ⊆ Xk.image (fun xk => ck⁻¹ * projRatio Qk A xk) := by
      intro s hs
      obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huv
      obtain ⟨xk, hxk, hEq⟩ := hsum_det p hp
      exact Finset.mem_image.mpr ⟨xk, hxk, hEq.symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hXk_card)
  have hA_le : Aset.card ≤ n := Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hXi_card)
  have hB_le : Bset.card ≤ n := Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hXj_card)
  obtain ⟨A', hA'sub, _, _, hA'card, _, hA'diff, _⟩ :=
    Additive.balog_szemeredi_gowers_cor (by omega : 0 < n) (by linarith : 0 < δ / 2) hA_le hB_le
      hΓadd_sub (by rw [hΓadd_card]; exact hΓ'_card) hS_le
  let Xi' := Xi0.filter (fun x => gi x ∈ A')
  have hXi'_img : Xi'.image gi = A' := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Xi']
    constructor
    · rintro ⟨x, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hA'sub hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hXi'_card : Xi'.card = A'.card := by
    rw [← hXi'_img]; exact (Finset.card_image_of_injOn (hgi_inj.mono (Finset.filter_subset _ _))).symm
  have hA'diff10 : (Finset.image₂ (· - ·) A' A').card ^ 10 ≤ n ^ 11 := by
    have h10 : ((Finset.image₂ (· - ·) A' A').card : ℝ) ^ 10 ≤ (1024 * (δ / 2)⁻¹ ^ 11 * n) ^ 10 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hA'diff 10
    have h2 : (1024 * (δ / 2)⁻¹ ^ 11 * n) ^ 10 = (1024 * (δ / 2)⁻¹ ^ 11) ^ 10 * (n : ℝ) ^ 10 := by ring
    have h3 : (1024 * (δ / 2)⁻¹ ^ 11) ^ 10 * (n : ℝ) ^ 10 ≤ (n : ℝ) * (n : ℝ) ^ 10 :=
      mul_le_mul_of_nonneg_right hδ_n1 (by positivity)
    have hfin : ((Finset.image₂ (· - ·) A' A').card : ℝ) ^ 10 ≤ (n : ℝ) ^ 11 :=
      h10.trans (h2 ▸ h3.trans (by rw [show (n : ℝ) * (n : ℝ) ^ 10 = (n : ℝ) ^ 11 by ring]))
    exact_mod_cast hfin
  -- Decompose Xi' along the parts of the multi-grid Xi; each part intersects Xi' in <= 70 * n^(66/70)
  obtain ⟨parts, hlen, hparts, hcov⟩ := hXi_grid
  have hXi'_sub : Xi' ⊆ Xi := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum_gen : ∀ (ps : List (Finset RP2)) (Z : Finset RP2),
      (∀ x ∈ Z, ∃ S ∈ ps, x ∈ S) → Z.card ≤ (ps.map (fun S => (S ∩ Z).card)).sum := by
    intro ps
    induction ps with
    | nil =>
      intro Z hcovZ
      have hemp : Z = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; obtain ⟨S, hS, _⟩ := hcovZ x hx; simp at hS
      rw [hemp]; simp
    | cons S rest ih =>
      intro Z hcovZ
      let Zrest := Z \ S
      have hcov_rest : ∀ x ∈ Zrest, ∃ T ∈ rest, x ∈ T := by
        intro x hx
        obtain ⟨T, hT, hxT⟩ := hcovZ x (Finset.mem_sdiff.mp hx).1
        rcases List.mem_cons.mp hT with rfl | hTrest
        · exact absurd hxT (Finset.mem_sdiff.mp hx).2
        · exact ⟨T, hTrest, hxT⟩
      have hsub : Z ⊆ (S ∩ Z) ∪ Zrest := by
        intro x hx; by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxS, hx⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := ih Zrest hcov_rest
      have h3 : (rest.map (fun T => (T ∩ Zrest).card)).sum ≤ (rest.map (fun T => (T ∩ Z).card)).sum := by
        clear ih h1 h2 hsub hcov_rest hcovZ
        induction rest with
        | nil => simp
        | cons T rs ihr =>
          simp only [List.map_cons, List.sum_cons]
          have hT : (T ∩ Zrest).card ≤ (T ∩ Z).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)
          omega
      simp only [List.map_cons, List.sum_cons]
      omega
  have hsum_le : Xi'.card ≤ (parts.map (fun S => (S ∩ Xi').card)).sum :=
    hsum_gen parts Xi' (fun x hx => hcov x (hXi'_sub hx))
  have hex_max : ∃ M : ℕ, M ^ 70 ≤ 70 ^ 70 * n ^ 66 ∧
      (parts.map (fun S => (S ∩ Xi').card)).sum ≤ parts.length * M := by
    clear hsum_le hcov hlen
    induction parts with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons S rest ih =>
      obtain ⟨M, hM, hsum⟩ := ih (fun T hT => hparts T (List.mem_cons_of_mem S hT))
      have hSgrid : IsRatioGrid n li q1 q2 (S ∩ Xi') :=
        isRatioGrid_subset (hparts S (List.mem_cons_self ..)) Finset.inter_subset_left
      have hSdiff : (Finset.image₂ (· - ·) ((S ∩ Xi').image gi) ((S ∩ Xi').image gi)).card ^ 10 ≤ n ^ 11 := by
        have himg : (S ∩ Xi').image gi ⊆ A' := by
          rw [← hXi'_img]; exact Finset.image_subset_image Finset.inter_subset_right
        have hle := Finset.card_le_card (Finset.image₂_subset (f := (· - ·)) himg himg)
        exact (Nat.pow_le_pow_left hle 10).trans hA'diff10
      have hS70 : (S ∩ Xi').card ^ 70 ≤ 70 ^ 70 * n ^ 66 :=
        concurrent_additive_vs_ratio_grid hn hQi_neA.symm (incident_meet_left hij) hQi_li hβ hSgrid
          (fun x hx => (hXi_mem x (hXi'_sub (Finset.mem_inter.mp hx).2)).2)
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).1).2)
          hSdiff
      refine ⟨max (S ∩ Xi').card M, ?_, ?_⟩
      · rcases max_cases (S ∩ Xi').card M with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · exact hS70
        · exact hM
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 : (S ∩ Xi').card ≤ max (S ∩ Xi').card M := le_max_left _ _
        have h2 : rest.length * M ≤ rest.length * max (S ∩ Xi').card M := Nat.mul_le_mul_left _ (le_max_right _ _)
        linarith
  obtain ⟨M, hM70, hsumM⟩ := hex_max
  have hXi'210 : Xi'.card ^ 210 ≤ 70 ^ 210 * n ^ 205 := by
    calc Xi'.card ^ 210 ≤ (parts.length * M) ^ 210 := Nat.pow_le_pow_left (hsum_le.trans hsumM) 210
      _ = (parts.length ^ 30) ^ 7 * (M ^ 70) ^ 3 := by ring
      _ ≤ n ^ 7 * (70 ^ 70 * n ^ 66) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hlen 7) (Nat.pow_le_pow_left hM70 3)
      _ = 70 ^ 210 * n ^ 205 := by ring
  have hXi'210R : (Xi'.card : ℝ) ^ 210 ≤ (70 : ℝ) ^ 210 * (n : ℝ) ^ 205 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hXi'210
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h
  have hlow : (1 / 16 : ℝ) * δ ^ 2 * (n : ℝ) ≤ Xi'.card := by rw [hXi'_card]; linarith only [hA'card]
  have hlow210 : ((1 / 16 : ℝ) * δ ^ 2 * (n : ℝ)) ^ 210 ≤ (Xi'.card : ℝ) ^ 210 :=
    pow_le_pow_left₀ (by positivity) hlow 210
  exact not_le.mpr hδ_n3 (hlow210.trans hXi'210R)

end Conjectures.Goldbach.GreenTao2013
