import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.SieveBands
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.PolyPowerset

/-! Each set of primes determines at most one term in a product over disjoint bands. -/

noncomputable section
namespace ShortAP.Sieve
open Finset FixedCluster

private def Piece (s : Finset ℕ) (r : ℝ) (f : ℤ → ℝ) : Prop :=
  ∃ c : Finset ℕ → ℝ, c ∅ = 1 ∧ (∀ a ⊆ s, |c a| ≤ 2000000^a.card) ∧
    (∀ a ⊆ s, c a ≠ 0 → (∏ p ∈ a, (p:ℝ)) ≤ r) ∧
    ∀ x : ℤ, f x = ∑ a ∈ s.powerset, c a * ∏ p ∈ a, rp p x

private theorem piece_one : Piece ∅ 1 (fun _ => 1) := by
  refine ⟨fun _ => 1,rfl,?_,?_,?_⟩
  · intro a ha
    simp [subset_empty.mp ha]
  · intro a ha _
    simp [subset_empty.mp ha]
  · simp

private theorem piece_mul {s t : Finset ℕ} {r u : ℝ} {f g : ℤ → ℝ}
    (hd : Disjoint s t) (hf : Piece s r f) (hg : Piece t u g) :
    Piece (s ∪ t) (r * u) (fun x => f x * g x) := by
  obtain ⟨c,c0,hc,hcr,he⟩ := hf
  obtain ⟨d,d0,hd',hdu,he'⟩ := hg
  have hs : ∀ a ⊆ s ∪ t, a ∩ s ∪ a ∩ t = a := by
    intro a ha
    rw [← inter_union_distrib_left, inter_eq_left.mpr ha]
  have dt (a : Finset ℕ) : Disjoint (a ∩ s) (a ∩ t) :=
    hd.mono (inter_subset_right) (inter_subset_right)
  refine ⟨fun a => c (a ∩ s) * d (a ∩ t), by simp [c0,d0], ?_, ?_, ?_⟩
  · intro a ha
    have hcard : a.card = (a ∩ s).card + (a ∩ t).card :=
      (congrArg card (hs a ha).symm).trans (card_union_of_disjoint (dt a))
    rw [abs_mul,hcard,pow_add]
    exact mul_le_mul (hc _ inter_subset_right) (hd' _ inter_subset_right)
      (abs_nonneg _) (by positivity)
  · intro a ha hn
    have h₁ := hcr (a ∩ s) inter_subset_right (left_ne_zero_of_mul hn)
    have h₂ := hdu (a ∩ t) inter_subset_right (right_ne_zero_of_mul hn)
    calc
      _ = (∏ p ∈ a ∩ s, (p:ℝ)) * ∏ p ∈ a ∩ t, (p:ℝ) := by
        rw [← prod_union (dt a), hs a ha]
      _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ ∏ p ∈ a ∩ s, (p:ℝ)).trans h₁)
  · intro x
    dsimp only
    rw [he,he',sum_mul_sum]
    have cuts {a b : Finset ℕ} (ha : a ⊆ s) (hb : b ⊆ t) :
        (a ∪ b) ∩ s = a ∧ (a ∪ b) ∩ t = b := by
      have h₁ := hd.mono (Subset.rfl (s := s)) hb
      have h₂ := hd.mono ha (Subset.rfl (s := t))
      simp [union_inter_distrib_right,inter_eq_left.mpr ha,inter_eq_left.mpr hb,
        disjoint_iff_inter_eq_empty.mp h₁.symm,disjoint_iff_inter_eq_empty.mp h₂]
    rw [← sum_product']
    refine sum_bij' (fun i _ => i.1 ∪ i.2) (fun a _ => (a ∩ s,a ∩ t)) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_product.mp hi
      exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha) (mem_powerset.mp hb))
    · intro a _
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_product.mp hi
      obtain ⟨h₁,h₂⟩ := cuts (mem_powerset.mp ha) (mem_powerset.mp hb)
      exact Prod.ext h₁ h₂
    · exact fun a ha => hs a (mem_powerset.mp ha)
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_product.mp hi
      obtain ⟨h₁,h₂⟩ := cuts (mem_powerset.mp ha) (mem_powerset.mp hb)
      rw [h₁,h₂,prod_union (hd.mono (mem_powerset.mp ha) (mem_powerset.mp hb))]
      ring

private theorem piece_poly {D : ℕ} {s : Finset ℕ} {r : ℝ} {f : ℤ → ℝ}
    (hr : 0 ≤ r) (hs : ∀ p ∈ s, Nat.Prime p ∧ D < p) (hf : Piece s r f) :
    Poly D ⌊r⌋₊ {0} 2000000 0 f := by
  obtain ⟨c,h0,hc,hz,he⟩ := hf
  let F := fun a : Finset ℕ => fun x : ℤ => c a * ∏ p ∈ a, rp p x
  refine poly_of_powerset_nonempty (F := F) (by norm_num) hs
    ⟨1,by simp,fun _ => by simp [F,h0]⟩ ?_ ?_ he
  · intro a ha _
    exact (AtomSet.single (A := {0}) (h := fun _ => 0) (by simp)
      (hc a ha)).congr (fun x => by simp [F])
  · intro a ha hl x
    have h : c a = 0 := by
      by_contra hn
      exact hl.not_ge ((Nat.le_floor_iff hr).mpr (by simpa using hz a ha hn))
    simp [F,h]

theorem bands_poly {X D : ℕ} (hx : 1 ≤ X) (g : ℕ → ℤ → ℝ) (d : ℕ → ℕ)
    (hcost : (∑ j ∈ range X, (d j : ℝ) * slope j) ≤ 1/100000)
    (hg : ∀ j : ℕ, ∃ c : Finset ℕ → ℝ, c ∅=1 ∧
      (∀ s ⊆ ps X D j, |c s| ≤ 2000000^s.card) ∧
      (∀ s ⊆ ps X D j, d j < s.card → c s = 0) ∧
      ∀ x : ℤ, g j x = ∑ s ∈ (ps X D j).powerset, c s * ∏ p ∈ s, rp p x) :
    Poly D ⌊(X:ℝ)^(1/100000 : ℝ)⌋₊ {0} 2000000 0 (fun x => ∏ j ∈ range X, g j x) := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have single (j : ℕ) : Piece (ps X D j) ((X:ℝ)^((d j:ℝ) * slope j)) (g j) := by
    obtain ⟨c,h0,hc,hdeg,hg'⟩ := hg j
    refine ⟨c,h0,hc,?_,hg'⟩
    intro s hs hn
    have hd : s.card ≤ d j := le_of_not_gt fun h => hn (hdeg s hs h)
    calc
      _ ≤ ∏ _p ∈ s, rad X j := prod_le_prod₀ (by intros; positivity)
        (fun _ hp => ps_upper (hs hp))
      _ = (rad X j)^s.card := prod_const _
      _ ≤ (rad X j)^(d j) := pow_le_pow_right₀ (rad_ge hx j) hd
      _ = _ := by rw [mul_comm,Real.rpow_mul_natCast (by positivity),rad]
  let U := fun J : ℕ => (range J).biUnion (ps X D)
  have combine (J : ℕ) : Piece (U J) ((X:ℝ)^(∑ j ∈ range J, (d j:ℝ)*slope j))
      (fun x => ∏ j ∈ range J, g j x) := by
    induction J with
    | zero => simpa [U] using piece_one
    | succ J ih =>
      have hd : Disjoint (U J) (ps X D J) := by
        refine disjoint_left.mpr fun _ hp hp' => ?_
        obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
        exact disjoint_left.mp (ps_disjoint hx D (mem_range.mp hj)) hp hp'
      have hU : U (J+1) = U J ∪ ps X D J := by
        unfold U
        rw [range_add_one, biUnion_insert, union_comm]
      simp only [hU,prod_range_succ,sum_range_succ,Real.rpow_add (by positivity : (0:ℝ) < X)]
      exact piece_mul hd ih (single J)
  refine piece_poly (s := U X) (by positivity) ?_ ?_
  · intro p hp
    obtain ⟨j,_,hp⟩ := mem_biUnion.mp hp
    exact ⟨ps_prime X D j p hp,(edge_ge X D _).trans_lt (mem_ps.mp hp).2.1⟩
  · obtain ⟨c,h0,hc,hz,he⟩ := combine X
    exact ⟨c,h0,hc,fun s hs hn => (hz s hs hn).trans
      (Real.rpow_le_rpow_of_exponent_le hx' hcost),he⟩

end ShortAP.Sieve
