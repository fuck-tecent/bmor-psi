import Conjectures.Erdos.P838.GeoSpliceData
import Conjectures.Erdos.P838.Growth

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem splice_fiber_le_exp {cap : Bool} {P L R : Finset Pt} {p q : Pt} {s : ℝ}
    (hP : Regular P) (hL : L ⊆ P) (hR : R ⊆ P)
    (hsep : ∀ a ∈ L, ∀ b ∈ R, x a < x b)
    (hgap : ∀ a ∈ L, ∀ b ∈ R, gap cap P a b ≤ s) (W : Finset Pt) :
    (((rootStarts cap L p ×ˢ rootEnds cap R q).filter (fun u => splice cap u = W)).card : ℝ)
      ≤ (chains cap P).card * Real.exp s := by
  let A := (rootStarts cap L p ×ˢ rootEnds cap R q).filter (fun u => splice cap u = W)
  by_cases hh : A.Nonempty
  · obtain ⟨u, hu⟩ := hh
    let e := (selectedBridge cap u).1
    let f := (selectedBridge cap u).2
    let t := time cap e f
    have hA (v : Finset Pt × Finset Pt) (hv : v ∈ A) :
        v.1 ∈ rootStarts cap L p ∧ v.2 ∈ rootEnds cap R q ∧ splice cap v = W :=
      ⟨(mem_product.mp (mem_filter.mp hv).1).1, (mem_product.mp (mem_filter.mp hv).1).2,
        (mem_filter.mp hv).2⟩
    have hbr := roots_selectedBridge hsep (hA u hu).1 (hA u hu).2.1
    have he : e ∈ L := (rootStarts_data (hA u hu).1).1 hbr.1
    have hf : f ∈ R := (rootEnds_data (hA u hu).2.1).1 hbr.2.1
    have hd := disjoint_of_x_lt hsep
    have hcnt : A.card ≤ (startChains cap P e t ×ˢ endChains cap P f t).card := by
      apply card_le_card_of_injOn (lost cap)
      · intro v hv
        obtain ⟨hv₁, hv₂, hvEq⟩ := hA v hv
        obtain ⟨hvL, hvC, _, _⟩ := rootStarts_data hv₁
        obtain ⟨hvR, hvD, _, _⟩ := rootEnds_data hv₂
        have hbrV := roots_selectedBridge hsep hv₁ hv₂
        have hbridge := splice_bridge_eq hP hL hR hd hvL hvR
          (rootStarts_data (hA u hu).1).1 (rootEnds_data (hA u hu).2.1).1 hbrV hbr
          (hvEq.trans (hA u hu).2.2.symm)
        have hlost := bridge_lost_mem hP (hvL.trans hL) (hvR.trans hR) hvC hvD
          (fun a ha b hb => hsep a (hvL ha) b (hvR hb)) hbrV
        rwa [hbridge] at hlost
      · intro v hv w hw heq
        obtain ⟨hv₁, hv₂, hvEq⟩ := hA v hv
        obtain ⟨hw₁, hw₂, hwEq⟩ := hA w hw
        exact splice_lost_recovery (rootStarts_data hv₁).1 (rootEnds_data hv₂).1
          (rootStarts_data hw₁).1 (rootEnds_data hw₂).1 hd (hvEq.trans hwEq.symm) heq
    have hE : 0 < ((endChains cap P e t).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (endChains_nonempty cap (hL he) t))
    have hF : 0 < ((endChains cap P f t).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (endChains_nonempty cap (hR hf) t))
    have hratio : ((endChains cap P f t).card : ℝ) / (endChains cap P e t).card ≤ Real.exp s := by
      have hx := Real.exp_le_exp.mpr (hgap e he f hf)
      change Real.exp (Real.log ((endChains cap P f t).card : ℝ) -
        Real.log ((endChains cap P e t).card : ℝ)) ≤ Real.exp s at hx
      rwa [Real.exp_sub, Real.exp_log hE, Real.exp_log hF] at hx
    have hleft : ((startChains cap P e t).card : ℝ) ≤
        (chains cap P).card / (endChains cap P e t).card := by
      apply (le_div_iff₀ hE).mpr
      rw [mul_comm]
      exact_mod_cast end_start_union_count (cap := cap) (v := e) (t := t) hP
    rw [card_product] at hcnt
    calc
      (A.card : ℝ) ≤ ((startChains cap P e t).card : ℝ) * (endChains cap P f t).card := by
        exact_mod_cast hcnt
      _ ≤ ((chains cap P).card / (endChains cap P e t).card) * (endChains cap P f t).card :=
        mul_le_mul_of_nonneg_right hleft hF.le
      _ = (chains cap P).card * (((endChains cap P f t).card : ℝ) / (endChains cap P e t).card) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
  · change (A.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hh, card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem rooted_product_card_le {P L R : Finset Pt} {p q : Pt} {s : ℝ}
    (hP : Regular P) (hL : L ⊆ P) (hR : R ⊆ P)
    (hsep : ∀ a ∈ L, ∀ b ∈ R, x a < x b)
    (hgap : ∀ (cap : Bool), ∀ a ∈ L, ∀ b ∈ R, gap cap P a b ≤ s) :
    (((rootStarts true L p).card * (rootEnds true R q).card) *
      ((rootStarts false L p).card * (rootEnds false R q).card) : ℝ)
      ≤ numConvex P * (prodCount P * Real.exp (2 * s)) := by
  let D (cap : Bool) := rootStarts cap L p ×ˢ rootEnds cap R q
  let A := D true ×ˢ D false
  let encode : ((Finset Pt × Finset Pt) × (Finset Pt × Finset Pt)) → Finset Pt × Finset Pt :=
    fun u => (splice true u.1, splice false u.2)
  let B := A.image encode
  have chainData (z : Finset Pt × Finset Pt) (hz : z ∈ B) :
      z.1 ⊆ P ∧ z.2 ⊆ P ∧ Chain true z.1 ∧ Chain false z.2 ∧
        Endpoints z.1 p q ∧ Endpoints z.2 p q := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨hw₁, hw₂⟩ := mem_product.mp hw
    obtain ⟨hcs, hce⟩ := mem_product.mp hw₁
    obtain ⟨hus, hue⟩ := mem_product.mp hw₂
    obtain ⟨hsub₁, hc₁, he₁⟩ := splice_data hP hL hR hsep hcs hce
    obtain ⟨hsub₂, hc₂, he₂⟩ := splice_data hP hL hR hsep hus hue
    exact ⟨hsub₁, hsub₂, hc₁, hc₂, he₁, he₂⟩
  have recover (z : Finset Pt × Finset Pt) (hz : z ∈ B) :
      boundary true (z.1 ∪ z.2) = z.1 ∧ boundary false (z.1 ∪ z.2) = z.2 := by
    obtain ⟨hs₁, hs₂, hc₁, hc₂, he₁, he₂⟩ := chainData z hz
    exact chain_union_boundaries he₁ he₂ hc₁ hc₂ (hP.inj.mono (union_subset hs₁ hs₂))
  have hB : B.card ≤ numConvex P := by
    apply card_le_card_of_injOn (fun z : Finset Pt × Finset Pt => z.1 ∪ z.2)
    · intro z hz
      obtain ⟨hs₁, hs₂, hc₁, hc₂, he₁, he₂⟩ := chainData z hz
      have hsub := union_subset hs₁ hs₂
      exact mem_filter.mpr ⟨mem_powerset.mpr hsub,
        chain_union_convexPos he₁ he₂ hc₁ hc₂ (hP.inj.mono hsub)⟩
    · intro u hu v hv he
      exact Prod.ext ((recover u hu).1.symm.trans ((congrArg (boundary true) he).trans (recover v hv).1))
        ((recover u hu).2.symm.trans ((congrArg (boundary false) he).trans (recover v hv).2))
  have fiberBound (z : Finset Pt × Finset Pt) :
      ((A.filter (fun u => encode u = z)).card : ℝ) ≤ prodCount P * Real.exp (2 * s) := by
    have hF : A.filter (fun u => encode u = z) =
        (D true).filter (fun u => splice true u = z.1) ×ˢ
          (D false).filter (fun u => splice false u = z.2) := by
      rcases z with ⟨z₁, z₂⟩
      ext u
      simp only [mem_filter, A, mem_product, encode, Prod.mk.injEq]
      tauto
    rw [hF, card_product, Nat.cast_mul]
    calc
      _ ≤ ((chains true P).card * Real.exp s) * ((chains false P).card * Real.exp s) :=
        mul_le_mul (splice_fiber_le_exp hP hL hR hsep (hgap true) z.1)
          (splice_fiber_le_exp hP hL hR hsep (hgap false) z.2)
          (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      _ = _ := by
        rw [show 2 * s = s + s by ring, Real.exp_add, prodCount, Nat.cast_mul]
        ring
  have hcount : (A.card : ℝ) ≤ (numConvex P : ℝ) * (prodCount P * Real.exp (2 * s)) := by
    have he := card_eq_sum_card_image encode A
    change A.card = ∑ z ∈ B, (A.filter (fun u => encode u = z)).card at he
    rw [he, Nat.cast_sum]
    calc
      _ ≤ ∑ _z ∈ B, (prodCount P : ℝ) * Real.exp (2 * s) :=
        sum_le_sum (fun z _ => fiberBound z)
      _ = (B.card : ℝ) * (prodCount P * Real.exp (2 * s)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB)
        (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  simpa only [A, D, card_product, Nat.cast_mul] using hcount

theorem rooted_product_log_le {P L R : Finset Pt} {p q : Pt} {s : ℝ}
    (hP : Regular P) (hL : L ⊆ P) (hR : R ⊆ P)
    (hsep : ∀ a ∈ L, ∀ b ∈ R, x a < x b) (hp : p ∈ L) (hq : q ∈ R)
    (hgap : ∀ (cap : Bool), ∀ a ∈ L, ∀ b ∈ R, gap cap P a b ≤ s) :
    Real.log ((rootStarts true L p).card : ℝ) + Real.log ((rootStarts false L p).card : ℝ) +
      Real.log ((rootEnds true R q).card : ℝ) + Real.log ((rootEnds false R q).card : ℝ)
        ≤ Real.log (numConvex P : ℝ) + Real.log (prodCount P : ℝ) + 2 * s := by
  let a : ℝ := (rootStarts true L p).card
  let b : ℝ := (rootEnds true R q).card
  let c : ℝ := (rootStarts false L p).card
  let d : ℝ := (rootEnds false R q).card
  have ha : 0 < a := Nat.cast_pos.mpr (card_pos.mpr (rootStarts_nonempty true hp))
  have hb : 0 < b := Nat.cast_pos.mpr (card_pos.mpr (rootEnds_nonempty true hq))
  have hc : 0 < c := Nat.cast_pos.mpr (card_pos.mpr (rootStarts_nonempty false hp))
  have hd : 0 < d := Nat.cast_pos.mpr (card_pos.mpr (rootEnds_nonempty false hq))
  have hN : 0 < (numConvex P : ℝ) := Nat.cast_pos.mpr (numConvex_pos P)
  have hC : 0 < (prodCount P : ℝ) := Nat.cast_pos.mpr (prodCount_pos ⟨p, hL hp⟩)
  have hcnt := rooted_product_card_le (p := p) (q := q) hP hL hR hsep hgap
  change a * b * (c * d) ≤ _ at hcnt
  have h := Real.log_le_log (mul_pos (mul_pos ha hb) (mul_pos hc hd)) hcnt
  rw [Real.log_mul (mul_pos ha hb).ne' (mul_pos hc hd).ne',
    Real.log_mul ha.ne' hb.ne', Real.log_mul hc.ne' hd.ne',
    Real.log_mul hN.ne' (mul_pos hC (Real.exp_pos _)).ne',
    Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  change Real.log a + Real.log c + Real.log b + Real.log d ≤ _
  linarith only [h]

end Erdos838
