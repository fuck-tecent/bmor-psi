import Mathlib
import Conjectures.TwinPrimes.F3ConicSubgroupParsevalPairing

-- SG: F3ConicSubgroupParsevalPairing by irosphis, using
-- F3ConicCubicBoxPoissonCrt by seraphinaxaihi.
-- Counterexample to the second bound of the task based on nap's Proposition 7.5.
namespace RowObstruction
open Polynomial Finset SG
open scoped Classical
noncomputable section

def mons (s : ℕ) : Finset SG.P := univ.image (SG.monicPoly s)

lemma mp_injective (s : ℕ) : Function.Injective (SG.monicPoly s) := by
  intro c e h
  exact SG.crtInj s (add_left_cancel (show (X : SG.P) ^ s + SG.poly s c = X ^ s + SG.poly s e from h))

lemma mem_mons {s : ℕ} {V : SG.P} : V ∈ mons s ↔ V.Monic ∧ V.natDegree = s := by
  constructor
  · rintro hv
    obtain ⟨c, _, rfl⟩ := mem_image.mp hv
    exact ⟨SG.crtMonic s c, SG.crtDeg s c⟩
  · rintro ⟨hm, hd⟩
    exact mem_image.mpr ⟨_, mem_univ _, (SG.ir_repr s V hm hd).symm⟩

lemma card_mons (s : ℕ) : (mons s).card = 3 ^ s := by
  unfold mons
  rw [card_image_of_injective _ (mp_injective s)]
  simp [ZMod.card]

def frees (s : ℕ) := (mons s).filter Squarefree

def sqCover (s u : ℕ) : Finset SG.P :=
  ((mons (s-u)) ×ˢ (mons (u-(s-u)))).image (fun z => z.1 ^ 2 * z.2)

lemma sqCover_size (s u : ℕ) (hu : s-u ≤ u) : (sqCover s u).card ≤ 3 ^ u := by
  unfold sqCover
  apply card_image_le.trans
  rw [card_product, card_mons, card_mons, ← pow_add, Nat.add_sub_of_le hu]

lemma sqCover_all (s : ℕ) :
    (mons s).filter (fun F => ¬ Squarefree F) ⊆
      ((range s).filter (fun u => s-u ≤ u)).biUnion (sqCover s) := by
  intro F hF
  obtain ⟨hmem, hbad⟩ := mem_filter.mp hF
  obtain ⟨hm, hdeg⟩ := mem_mons.mp hmem
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hm.ne_zero] at hbad
  push Not at hbad
  obtain ⟨g, hg, hd⟩ := hbad
  let D := normalize g
  have hD : D.Monic := monic_normalize hg.ne_zero
  have hpos : 0 < D.natDegree := by
    dsimp [D]
    rw [natDegree_normalize]
    exact hg.natDegree_pos
  have divD : D ^ 2 ∣ F := by
    rw [pow_two]
    exact dvd_trans (mul_dvd_mul (normalize_associated g).dvd (normalize_associated g).dvd) hd
  obtain ⟨E, hE⟩ := divD
  rw [hE] at hm hdeg
  have em : E.Monic := (hD.pow 2).of_mul_monic_left hm
  rw [(hD.pow 2).natDegree_mul em, hD.natDegree_pow] at hdeg
  refine mem_biUnion.mpr ⟨s - D.natDegree, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, ?_⟩
  have hdD : D.natDegree = s - (s - D.natDegree) := by omega
  have hdE : E.natDegree = s - D.natDegree - (s - (s - D.natDegree)) := by omega
  exact mem_image.mpr ⟨(D,E), mem_product.mpr ⟨mem_mons.mpr ⟨hD, hdD⟩,
    mem_mons.mpr ⟨em, hdE⟩⟩, hE.symm⟩

lemma free_bound (s : ℕ) : (3:ℝ)^s ≤ 2 * ((frees s).card : ℝ) := by
  let J := (range s).filter (fun u => s-u ≤ u)
  have bound : ((mons s).filter (fun F => ¬ Squarefree F)).card ≤ ∑ u ∈ range s, 3 ^ u := by
    calc
      _ ≤ (J.biUnion (sqCover s)).card := card_le_card (sqCover_all s)
      _ ≤ ∑ u ∈ J, (sqCover s u).card := card_biUnion_le
      _ ≤ ∑ u ∈ J, 3 ^ u := sum_le_sum fun u hu => sqCover_size s u (mem_filter.mp hu).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  have h := card_filter_add_card_filter_not (s := mons s) Squarefree
  rw [card_mons] at h
  have ht : (∑ u ∈ range s, (3:ℕ)^u) * 2 + 1 = 3 ^ s := geom_sum_mul_add 2 s
  have h' : (3:ℕ)^s ≤ 2 * (frees s).card := by unfold frees; omega
  exact_mod_cast h'

lemma mem_ir {d : ℕ} {c : SG.Vec d} (hc : c ∈ SG.ir d) : Irreducible (SG.monicPoly d c) :=
  (mem_filter.mp hc).2

lemma avoids {V : SG.P} (hv : V.Monic) (hs : Squarefree V) {p : SG.P} (hp : Irreducible p) :
    ¬ p ^ 2 ∣ V := by
  rw [pow_two]
  exact (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hv.ne_zero).mp hs p hp

def reps (N : ℕ) (V : SG.P) : ℕ :=
  ∑ d ∈ range (N+1), d * (@Finset.filter (Fin d → ZMod 3)
    (fun c => Irreducible (SG.monicPoly d c) ∧ (SG.monicPoly d c)^2 ∣ V)
    (Classical.decPred _) univ).card

def lone (a d : ℕ) (V : SG.P) : ℕ :=
  if a < d then d * (@Finset.filter (Fin d → ZMod 3)
    (fun c => Irreducible (SG.monicPoly d c) ∧ SG.monicPoly d c ∣ V ∧ ¬ (SG.monicPoly d c)^2 ∣ V)
    (Classical.decPred _) univ).card else 0

abbrev bad (N H a : ℕ) (b : ℝ) (V : SG.P) : Prop :=
  reps N V ≤ H ∧ b < ((∑ d ∈ range (N+1), lone a d V : ℕ) : ℝ)

lemma bad_of_large {N H a l : ℕ} {b : ℝ} {V : SG.P} {c : SG.Vec l}
    (hm : V.Monic) (hs : Squarefree V) (hc : c ∈ SG.ir l) (hd : SG.monicPoly l c ∣ V)
    (hl : l ≤ N) (ha : a < l) (hb : b < (l:ℝ)) : bad N H a b V := by
  constructor
  · have hr : reps N V = 0 := by
      unfold reps
      apply sum_eq_zero
      intro d _
      have he : @Finset.filter (Fin d → ZMod 3)
          (fun t => Irreducible (SG.monicPoly d t) ∧ (SG.monicPoly d t)^2 ∣ V)
          (Classical.decPred _) univ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        simp only [mem_filter] at ht
        exact avoids hm hs ht.2.1 ht.2.2
      rw [he, card_empty, mul_zero]
    exact hr.le.trans (Nat.zero_le _)
  · have hv : l ≤ lone a l V := by
      unfold lone
      rw [ite_eq_left ha]
      apply Nat.le_mul_of_pos_right
      refine card_pos.mpr ⟨c, ?_⟩
      simp only [mem_filter]
      exact ⟨mem_univ _, mem_ir hc, hd, avoids hm hs (mem_ir hc)⟩
    have htot : l ≤ ∑ d ∈ range (N+1), lone a d V :=
      hv.trans (single_le_sum (f := fun d => lone a d V) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le hl)))
    exact hb.trans_le (by exact_mod_cast htot)

def hits (N H a : ℕ) (b : ℝ) (p : SG.P) :=
  (mons N).filter (fun V => bad N H a b V ∧ p ∣ V)

def chunk (N d : ℕ) (p : SG.P) (s : ℕ) : Finset SG.P :=
  ((SG.ir (N-d-s)) ×ˢ (frees s)).image (fun z => SG.monicPoly (N-d-s) z.1 * (p * z.2))

def fits (N L d a : ℕ) (b : ℝ) : Prop :=
  L ≤ d ∧ ∀ s, s < L → 4 ≤ N-d-s ∧ d+L < N-d-s ∧ a < N-d-s ∧ b < ((N-d-s : ℕ):ℝ)

lemma collision {p R R' B B' : SG.P} (hp : p ≠ 0) (hm : R.Monic) (hm' : R'.Monic)
    (hi : Irreducible R) (hi' : Irreducible R') (hne : B' ≠ 0)
    (hlt : (p*B').natDegree < R.natDegree) (he : R * (p*B) = R' * (p*B')) :
    R = R' ∧ B = B' := by
  have hd : R ∣ R' * (p*B') := by rw [← he]; exact dvd_mul_right _ _
  have hd' := (hi.prime.dvd_or_dvd hd).resolve_right
    (fun h => hlt.not_ge (natDegree_le_of_dvd h (mul_ne_zero hp hne)))
  have hrr := eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hd')
  rw [← hrr] at he
  exact ⟨hrr, mul_left_cancel₀ hp (mul_left_cancel₀ hm.ne_zero he)⟩

lemma resolve_pair {N L d a s t : ℕ} {b : ℝ} {p B B' : SG.P}
    (hfit : fits N L d a b) (hp : p.Monic) (hd : p.natDegree = d)
    (hs : s < L) (ht : t < L) {c : SG.Vec (N-d-s)} {e : SG.Vec (N-d-t)}
    (hc : c ∈ SG.ir (N-d-s)) (he : e ∈ SG.ir (N-d-t)) (hB' : B' ∈ frees t)
    (heq : SG.monicPoly (N-d-s) c * (p*B) = SG.monicPoly (N-d-t) e * (p*B')) :
    SG.monicPoly (N-d-s) c = SG.monicPoly (N-d-t) e ∧ B = B' := by
  obtain ⟨hm, hdeg⟩ := mem_mons.mp (mem_filter.mp hB').1
  apply collision hp.ne_zero (crtMonic _ _) (crtMonic _ _) (mem_ir hc) (mem_ir he) hm.ne_zero _ heq
  rw [hp.natDegree_mul hm, hdeg, hd, crtDeg]
  exact lt_trans (Nat.add_lt_add_left ht d) (hfit.2 s hs).2.1

lemma disj_chunks {N L d a : ℕ} {b : ℝ} {p : SG.P}
    (hfit : fits N L d a b) (hp : p.Monic) (hd : p.natDegree = d) :
    (↑(range L) : Set ℕ).PairwiseDisjoint (chunk N d p) := by
  intro s hs t ht hne
  apply disjoint_left.mpr
  intro V hV hV'
  obtain ⟨⟨c,B⟩, hx, rfl⟩ := mem_image.mp hV
  obtain ⟨⟨e,B'⟩, hy, heq⟩ := mem_image.mp hV'
  obtain ⟨hc, hB⟩ := mem_product.mp hx
  obtain ⟨he, hB'⟩ := mem_product.mp hy
  have hh : B = B' := (resolve_pair hfit hp hd (mem_range.mp hs) (mem_range.mp ht) hc he hB' heq.symm).2
  exact hne (((mem_mons.mp (mem_filter.mp hB).1).2.symm.trans (congrArg natDegree hh)).trans
    (mem_mons.mp (mem_filter.mp hB').1).2)

lemma chunk_card {N L d a s : ℕ} {b : ℝ} {p : SG.P}
    (hfit : fits N L d a b) (hp : p.Monic) (hd : p.natDegree = d) (hs : s < L) :
    (chunk N d p s).card = (SG.ir (N-d-s)).card * (frees s).card := by
  unfold chunk
  rw [← card_product]
  apply card_image_of_injOn
  rintro ⟨c,B⟩ hx ⟨e,B'⟩ hy heq
  obtain ⟨hc, _⟩ := mem_product.mp hx
  obtain ⟨he, hB'⟩ := mem_product.mp hy
  obtain ⟨hr,hb⟩ := resolve_pair hfit hp hd hs hs hc he hB' heq
  exact Prod.ext (mp_injective _ hr) hb

lemma chunk_good {N L d H a s : ℕ} {b : ℝ} {x : SG.Vec d}
    (hfit : fits N L d a b) (hx : x ∈ SG.ir d) (hs : s < L) :
    chunk N d (SG.monicPoly d x) s ⊆ hits N H a b (SG.monicPoly d x) := by
  intro V hV
  obtain ⟨⟨c,B⟩, hpair, rfl⟩ := mem_image.mp hV
  obtain ⟨hc,hB⟩ := mem_product.mp hpair
  obtain ⟨hBm,hBf⟩ := mem_filter.mp hB
  obtain ⟨hm,hdeg⟩ := mem_mons.mp hBm
  have hp := SG.crtMonic d x
  have hr := SG.crtMonic (N-d-s) c
  obtain ⟨h4,hsep,ha,hb⟩ := hfit.2 s hs
  have hps : Squarefree (SG.monicPoly d x * B) := by
    have hlt : B.natDegree < d := hdeg.trans_lt (hs.trans_le hfit.1)
    exact squarefree_mul_iff.mpr ⟨(SG.crtCop hx hm.ne_zero hlt).isRelPrime, (mem_ir hx).squarefree, hBf⟩
  have hdegP : (SG.monicPoly d x * B).natDegree = d+s := by rw [hp.natDegree_mul hm, crtDeg, hdeg]
  have ht : (SG.monicPoly d x * B).natDegree < N-d-s := by omega
  have hsf : Squarefree (SG.monicPoly (N-d-s) c * (SG.monicPoly d x * B)) :=
    squarefree_mul_iff.mpr ⟨(SG.crtCop hc (hp.mul hm).ne_zero ht).isRelPrime, (mem_ir hc).squarefree, hps⟩
  have hmon := hr.mul (hp.mul hm)
  refine mem_filter.mpr ⟨mem_mons.mpr ⟨hmon, ?_⟩,
    bad_of_large hmon hsf hc (dvd_mul_right _ _) (by omega) ha hb, dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩
  rw [hr.natDegree_mul (hp.mul hm), crtDeg, hdegP]
  omega

lemma chunk_bound {N L d a s : ℕ} {b : ℝ} {p : SG.P}
    (hfit : fits N L d a b) (hp : p.Monic) (hd : p.natDegree = d) (hs : s < L) :
    (3:ℝ)^(N-d) ≤ 4 * N * ((chunk N d p s).card : ℝ) := by
  have h4 := (hfit.2 s hs).1
  have heq : N-d-s+s = N-d := by omega
  rw [chunk_card hfit hp hd hs, Nat.cast_mul]
  calc
    _ = (3:ℝ)^(N-d-s) * 3^s := by rw [← pow_add, heq]
    _ ≤ (2 * ((N-d-s : ℕ):ℝ) * ((SG.ir (N-d-s)).card : ℝ)) * (2 * ((frees s).card : ℝ)) :=
      mul_le_mul (SG.ir_lb _ h4) (free_bound s) (by positivity) (by positivity)
    _ ≤ (2 * (N:ℝ) * ((SG.ir (N-d-s)).card : ℝ)) * (2 * ((frees s).card : ℝ)) := by
      gcongr
      omega
    _ = _ := by ring

lemma hits_bound {N L d H a : ℕ} {b : ℝ} {x : SG.Vec d}
    (hN : N = 1001*L) (hL : 0 < L) (hfit : fits N L d a b) (hx : x ∈ SG.ir d) :
    (3:ℝ)^(N-d) ≤ 4004 * ((hits N H a b (SG.monicPoly d x)).card : ℝ) := by
  let p := SG.monicPoly d x
  have hp : p.Monic := crtMonic _ _
  have hd : p.natDegree = d := crtDeg _ _
  have sub : (range L).biUnion (chunk N d p) ⊆ hits N H a b p := by
    intro V hV
    obtain ⟨s, hs, hv⟩ := mem_biUnion.mp hV
    exact chunk_good hfit hx (mem_range.mp hs) hv
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by positivity)
  calc
    _ = ∑ _s ∈ range L, (3:ℝ)^(N-d) := by simp
    _ ≤ ∑ s ∈ range L, 4 * (N:ℝ) * ((chunk N d p s).card : ℝ) :=
      sum_le_sum fun s hs => chunk_bound hfit hp hd (mem_range.mp hs)
    _ = 4 * (N:ℝ) * (((range L).biUnion (chunk N d p)).card : ℝ) := by
      rw [card_biUnion (disj_chunks hfit hp hd), Nat.cast_sum, mul_sum]
    _ ≤ 4 * (N:ℝ) * ((hits N H a b p).card : ℝ) := by
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) (by positivity)
    _ = _ := by
      have heq : (N:ℝ) = 1001 * (L:ℝ) := by exact_mod_cast hN
      rw [heq]
      unfold p
      ring

abbrev band (n d : ℕ) : Prop :=
  (1 / 3 - 2 * ((1 : ℝ) / ((10 ^ 40 : ℕ) : ℝ))) * (n : ℝ) ≤ (d : ℝ) ∧
  (d : ℝ) ≤ (1 / 3 - ((1 : ℝ) / ((10 ^ 40 : ℕ) : ℝ))) * (n : ℝ)

def mass (n N : ℕ) (q : ℝ) : ℝ :=
  ∑ d ∈ range (N+1), if band n d then ((SG.ir d).card : ℝ) * q ^ (-(d : ℤ)) else 0

def reward (n N H a : ℕ) (b q : ℝ) (V : SG.P) : ℝ :=
  if bad N H a b V then
    (1 / mass n N q) * ∑ d ∈ range (N+1), if band n d then SG.ct d V else 0
  else 0

def raw (n N H a : ℕ) (b : ℝ) (V : SG.P) : ℝ :=
  ∑ d ∈ range (N+1), if band n d then (if bad N H a b V then SG.ct d V else 0) else 0

lemma reward_eq {n N H a : ℕ} {b : ℝ} (V : SG.P) (hm : 0 < mass n N 3) :
    mass n N 3 * reward n N H a b 3 V = raw n N H a b V := by
  unfold reward raw
  by_cases h : bad N H a b V
  · simp only [ite_eq_left h]
    rw [← mul_assoc, mul_one_div_cancel hm.ne', one_mul]
  · simp [h]

lemma ct_eq (N H a d : ℕ) (b : ℝ) (V : SG.P) :
    (if bad N H a b V then SG.ct d V else 0) =
      ∑ x ∈ SG.ir d, if bad N H a b V ∧ SG.monicPoly d x ∣ V then (1:ℝ) else 0 := by
  by_cases h : bad N H a b V
  · rw [ite_eq_left h, sum_boole]
    unfold SG.ct SG.ir
    congr 2
    ext c
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun z => ⟨z.1, h, z.2⟩, fun z => ⟨z.1, z.2.2⟩⟩
  · simp [h]

lemma zpow_eq {N d : ℕ} (hd : d ≤ N) :
    (3:ℝ)^N * 3^(-(d:ℤ)) = 3^(N-d) := by
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_eq_iff (by positivity : (3:ℝ)^d ≠ 0),
    ← pow_add, Nat.sub_add_cancel hd]

lemma ct_bound {N L H a d : ℕ} {b : ℝ} (hN : N = 1001 * L) (hL : 0 < L) (hd : d ≤ N)
    (hfit : fits N L d a b) :
    (3:ℝ)^N * (((SG.ir d).card:ℝ) * 3^(-(d:ℤ))) ≤
      4004 * ∑ V ∈ mons N, if bad N H a b V then SG.ct d V else 0 := by
  simp_rw [ct_eq]
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ _x ∈ SG.ir d, (3:ℝ)^(N-d) := by
      rw [sum_const, nsmul_eq_mul, ← zpow_eq hd]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      rw [sum_boole]
      exact hits_bound hN hL hfit hx

lemma raw_bound {n N L H a : ℕ} {b : ℝ} (hN : N = 1001 * L) (hL : 0 < L)
    (hf : ∀ d, band n d → fits N L d a b) :
    (3:ℝ)^N * mass n N 3 ≤ 4004 * ∑ V ∈ mons N, raw n N H a b V := by
  unfold raw mass
  rw [sum_comm (s := mons N), mul_sum, mul_sum]
  refine sum_le_sum fun d hd => ?_
  by_cases hb : band n d
  · simp only [ite_eq_left hb]
    exact ct_bound hN hL (Nat.le_of_lt_succ (mem_range.mp hd)) (hf d hb)
  · simp [hb]

lemma mass_pos {n N d : ℕ} (hd : d ≤ N) (hd4 : 4 ≤ d) (hb : band n d) : 0 < mass n N 3 := by
  have hc : 0 < ((SG.ir d).card : ℝ) := by
    by_contra! he
    have hh := SG.ir_lb d hd4
    have hle := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * (d:ℝ)) he
    exact (not_lt_of_ge (hh.trans hle)) (by positivity)
  unfold mass
  apply sum_pos'
  · intro i _
    split <;> positivity
  · exact ⟨d, mem_range.mpr (Nat.lt_succ_of_le hd), by rw [ite_eq_left hb]; positivity⟩

lemma not_small {n N L H a : ℕ} {b : ℝ} (hN : N = 1001 * L) (hL : 0 < L)
    (hf : ∀ d, band n d → fits N L d a b) (hm : 0 < mass n N 3) :
    ¬ (∑ V ∈ mons N, reward n N H a b 3 V) < (3:ℝ)^N * (7/40000) := by
  intro hlt
  have h := raw_bound (H := H) hN hL hf
  simp_rw [← reward_eq _ hm] at h
  rw [← mul_sum] at h
  have ht := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hm) (by norm_num : (0:ℝ) < 4004)
  have he := h.trans_lt ht
  have hp : 0 < (3:ℝ)^N * mass n N 3 := by positivity
  linarith only [he, hp]

-- At fixed box coordinates the translation permutes the full set of possible seeds.
lemma permute {N : ℕ} (f : SG.P → ℝ) {D : SG.P} (hD : D.natDegree < N) :
    ∑ U ∈ mons N, f (U + D) = ∑ U ∈ mons N, f U := by
  have hi : Function.Injective (fun U : SG.P => U + D) := by
    intro U V he
    exact add_right_cancel he
  have hsub : (mons N).image (fun U => U + D) ⊆ mons N := by
    intro V hv
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hv
    obtain ⟨hm, hd⟩ := mem_mons.mp hU
    have hlt := hD.trans_eq hd.symm
    exact mem_mons.mpr ⟨hm.add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans hd⟩
  have he := eq_of_subset_of_card_le hsub (card_image_of_injective _ hi).ge
  exact (sum_image (f := f) hi.injOn).symm.trans (congrArg (fun t : Finset SG.P => ∑ U ∈ t, f U) he)

lemma short_poly {k : ℕ} (c : SG.Vec k) : (SG.poly k c).natDegree ≤ k-1 := by
  unfold SG.poly
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have hi := i.isLt; omega)

def shift (S : SG.P) (k : ℕ) (xy : SG.Vec k × SG.Vec k) : SG.P :=
  S^3 * (SG.poly k xy.1 ^ 3 - X * SG.poly k xy.2 ^ 3)

lemma short_shift {N k : ℕ} {S : SG.P} (hk : 0 < k) (hn : 3*S.natDegree + 3*k ≤ N)
    (xy : SG.Vec k × SG.Vec k) : (shift S k xy).natDegree < N := by
  have h1 := short_poly xy.1
  have h2 := short_poly xy.2
  have hX : (X * SG.poly k xy.2 ^ 3).natDegree ≤ 1 + 3 * (SG.poly k xy.2).natDegree := by
    apply natDegree_mul_le.trans
    rw [natDegree_X, natDegree_pow]
  have hs := natDegree_sub_le (SG.poly k xy.1 ^ 3) (X * SG.poly k xy.2 ^ 3)
  rw [natDegree_pow] at hs
  unfold shift
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow]
  omega

lemma box_average {N k : ℕ} {S : SG.P} (hk : 0 < k) (hn : 3*S.natDegree + 3*k ≤ N)
    (f : SG.P → ℝ) (h : ∀ U ∈ mons N,
      (∑ xy : SG.Vec k × SG.Vec k, f (U + shift S k xy)) / (3:ℝ)^(k+k) < 7/40000) :
    (∑ V ∈ mons N, f V) < (3:ℝ)^N * (7/40000) := by
  have hne : (mons N).Nonempty := card_pos.mp (by rw [card_mons]; positivity)
  have ht := sum_lt_sum_of_nonempty hne h
  rw [← sum_div, sum_comm] at ht
  simp_rw [fun xy => permute f (short_shift hk hn xy)] at ht
  have hc : Fintype.card (SG.Vec k × SG.Vec k) = 3^(k+k) := by
    simp [SG.Vec, ZMod.card, pow_add]
  rw [sum_const, nsmul_eq_mul, card_univ, hc, sum_const, nsmul_eq_mul, card_mons] at ht
  push_cast at ht
  rwa [mul_comm, mul_div_cancel_right₀ _ (by positivity : (3:ℝ)^(k+k) ≠ 0)] at ht

lemma band_exact (T d : ℕ) : band (3*(10^42*T)) d ↔
    10^42*T ≤ d + 600*T ∧ d + 300*T ≤ 10^42*T := by
  have he : band (3*(10^42*T)) d ↔
      (10:ℝ)^42*T ≤ d + 600*(T:ℝ) ∧ (d:ℝ) + 300*T ≤ 10^42*(T:ℝ) := by
    unfold band
    push_cast
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  rw [he]
  norm_cast

lemma fits_all (T : ℕ) (_hT : 0 < T) (n N L H a : ℕ) (b : ℝ)
    (hn : n = 3*(10^42*T)) (hN : N = n+L) (hL : L = 3*10^39*T)
    (hH : H = 3*T) (ha : a = n/3 - 5*H) (hb : b = 2*(a:ℝ) - H) :
    ∀ d, band n d → fits N L d a b := by
  intro d h
  rw [hn, band_exact] at h
  refine ⟨by omega, fun s hs => ⟨by omega, by omega, by omega, ?_⟩⟩
  have he : 2*a < N-d-s := by omega
  rw [hb]
  exact lt_of_le_of_lt (sub_le_self _ (by positivity)) (by exact_mod_cast he)

lemma positive_all (T : ℕ) (hT : 0 < T) (n N : ℕ) (hn : n = 3*(10^42*T)) (hN : n ≤ N) :
    0 < mass n N 3 := by
  apply mass_pos (d := 10^42*T - 300*T) (by omega) (by omega)
  rw [hn, band_exact]
  omega

end
end RowObstruction

open RowObstruction

set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Refute4f573c88d7f45cb2c57b9f83 : ¬ ((
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let QstarOf : ℕ → Polynomial K := fun C =>
    (Finset.range (C + 1)).lcm (fun d =>
      (Finset.univ : Finset (Fin d → K)).lcm (fun c => (monicPoly d c) ^ 3));
  ∀ (K_gap : ℕ), ∃ (n₀ : ℕ),
    ∀ (C n r : ℕ), 1 ≤ C → n₀ ≤ n →
      (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) → ¬(3 ∣ n + r) →
      ∀ (k₁ k₂ : ℕ) (S U₀ : Polynomial K),
        S.Monic → QstarOf C ∣ S → 10 ^ 48 * S.natDegree ≤ 2 * n →
        (2 * (n + r)) / 3 ≤ k₁ + k₂ + K_gap →
        k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
        U₀ ≠ 0 → n - n / 1000 ≤ U₀.natDegree → U₀.natDegree ≤ n + n / 1000 →
        3 * S.natDegree + 3 * max k₁ k₂ ≤ U₀.natDegree →
        let N_box : ℕ := U₀.natDegree;
        (let g₀ : Polynomial K := EuclideanDomain.gcd U₀ (S ^ 3);
         let N' : ℕ := N_box - g₀.natDegree;
         (((@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
             (fun xy =>
               let U := U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
               let Utilde := U / g₀;
               (∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ Utilde ∧
                 (1 : ℝ) / 10 * (N' : ℝ) < (p.natDegree : ℝ)) ∧
               (∀ p : Polynomial K, p.Monic → Irreducible p → p ∣ Utilde →
                 (p.natDegree : ℝ) ≤ (33 : ℝ) / 100 * (N' : ℝ)))
             (Classical.decPred _) Finset.univ).card : ℝ) / ((q : ℝ) ^ (k₁ + k₂))
           ≥ (7 / 10000 : ℝ))) ∧
        (let delta : ℝ := (1 : ℝ) / ((10 ^ 40 : ℕ) : ℝ);
         let H : ℕ := n / 10 ^ 42;
         let a : ℕ := n / 3 - 5 * H;
         let b : ℝ := (2 * a : ℝ) - (H : ℝ);
         let p₁ : ℝ :=
           ∑ d ∈ Finset.range (N_box + 1),
             if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
               (((@Finset.filter (Fin d → K)
                 (fun c => Irreducible (monicPoly d c)) (Classical.decPred _) Finset.univ).card : ℝ) *
                 (q : ℝ) ^ (-(d : ℤ)))
             else 0;
         let f₁ : Polynomial K → ℝ := fun V =>
           (1 / p₁) * ∑ d ∈ Finset.range (N_box + 1),
             if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
               ((@Finset.filter (Fin d → K)
                 (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V)
                 (Classical.decPred _) Finset.univ).card : ℝ)
             else 0;
         let repDeg : Polynomial K → ℕ := fun V =>
           ∑ d ∈ Finset.range (N_box + 1),
             d * (@Finset.filter (Fin d → K)
               (fun c => Irreducible (monicPoly d c) ∧ (monicPoly d c) ^ 2 ∣ V)
               (Classical.decPred _) Finset.univ).card;
         let bigSimpleDeg : Polynomial K → ℕ := fun V =>
           ∑ d ∈ Finset.range (N_box + 1),
             if a < d then
               d * (@Finset.filter (Fin d → K)
                 (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V ∧ ¬((monicPoly d c) ^ 2 ∣ V))
                 (Classical.decPred _) Finset.univ).card
             else 0;
         ((∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
             let V := U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
             if repDeg V ≤ H ∧ b < (bigSimpleDeg V : ℝ) then f₁ V else 0) /
             ((q : ℝ) ^ (k₁ + k₂)))
           < (7 / 40000 : ℝ))
)) := by
  classical
  intro conjecture
  obtain ⟨n₀, bound⟩ := conjecture (ZMod 3) 0
  clear conjecture
  obtain ⟨S, hs, hq⟩ : ∃ S : SG.P, S.Monic ∧ SG.QstarOf 1 ∣ S :=
    ⟨normalize (SG.QstarOf 1), Polynomial.monic_normalize (SG.qstar_ne 1),
      (normalize_associated _).symm.dvd⟩
  obtain ⟨T, hT0⟩ : ∃ T : ℕ, T = n₀ + 10^48 * S.natDegree + 1 := ⟨_, rfl⟩
  let n := 3 * (10^42 * T)
  let L := 3 * 10^39 * T
  let N := n + L
  let H := n / 10^42
  let r := H + 1
  let k := 10^42 * T + T
  let a := n/3 - 5*H
  let b : ℝ := 2 * (a:ℝ) - H
  have hT : 0 < T := by omega
  have hL : 0 < L := by omega
  have hn : n₀ ≤ n := by omega
  have hnN : n ≤ N := by omega
  have hN : N = 1001 * L := by omega
  have hH : H = 3 * T := by omega
  have hr : ¬ 3 ∣ n + r := by omega
  have hs' : 10^48 * S.natDegree ≤ 2*n := by omega
  have hk : 0 < k := by omega
  have hk' : 2 * (n + r) / 3 ≤ k+k+0 := by omega
  have hlow : n - n/1000 ≤ N := by omega
  have hhigh : N ≤ n + n/1000 := by omega
  have hbox : 3 * S.natDegree + 3 * k ≤ N := by omega
  have hfit := fits_all T hT n N L H a b rfl rfl rfl hH rfl rfl
  have hm := positive_all T hT n N rfl hnN
  apply not_small (H := H) hN hL hfit hm
  apply box_average hk hbox
  intro U hu
  obtain ⟨hmon, hdeg⟩ := mem_mons.mp hu
  have hU := bound 1 n r (by decide) hn (Or.inr rfl) hr k k S U hs hq hs' hk'
    (by omega) (by omega) hmon.ne_zero (hdeg.symm ▸ hlow) (hdeg.symm ▸ hhigh)
    (by rw [max_self, hdeg]; exact hbox)
  have hrow := hU.2
  change (∑ xy : SG.Vec k × SG.Vec k,
      reward n U.natDegree H a b (Fintype.card (ZMod 3) : ℝ) (U + shift S k xy)) /
      (Fintype.card (ZMod 3) : ℝ) ^ (k+k) < (7/40000 : ℝ) at hrow
  rw [hdeg, ZMod.card] at hrow
  exact_mod_cast hrow
