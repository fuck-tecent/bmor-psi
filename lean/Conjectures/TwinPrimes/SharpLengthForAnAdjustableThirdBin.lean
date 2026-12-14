import Mathlib

namespace Adjustable

noncomputable def loadBin (n : ℕ) (x : ℕ → ℝ) (f : ℕ → Fin 3) (k : Fin 3) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, if f i=k then x i else 0

def pack (A B C H : ℝ) (n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ (f : ℕ → Fin 3) (t : ℝ), 0 ≤ t ∧ t ≤ H ∧
    loadBin n x f 0 ≤ A ∧ loadBin n x f 1 ≤ B+t ∧ loadBin n x f 2 ≤ C+H-t

def test (D r A B C H : ℝ) (n : ℕ) : Prop := ∀ x : ℕ → ℝ,
  let I := Finset.Icc 1 n
  (∀ j ∈ I, 0 < x j ∧ x j ≤ r) → (∀ i ∈ I, ∀ j ∈ I, i ≤ j → x j ≤ x i) →
  (∀ j ∈ I, Even j → (∑ i ∈ Finset.Icc 1 j, x i)+2*x j ≤ D) → pack A B C H n x

def ok (D r A B C H : ℝ) : Prop :=
  0 < D ∧ 0 < r ∧ r ≤ D/2 ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ H ∧ A+B+C+H=D

def works (k : ℕ) (h : ℝ) : Prop := ∀ D r A B C H, ok D r A B C H → h*D ≤ H →
  (∀ n ≤ 2*k-1, test D r A B C H n) → ∀ n, test D r A B C H n

noncomputable def triple (D s : ℝ) (f : Fin 3 → Fin 3) (k : Fin 3) : ℝ :=
  ∑ i : Fin 3, if f i=k then (if i=0 then s else min s ((D-s)/3)) else 0

def cut (D r A B C H : ℝ) (b : Bool) (f : Fin 3 → Fin 3) : Set ℝ := {s : ℝ |
  s ∈ Set.Icc 0 r ∧ (if b then s ≤ D/4 else D/4 ≤ s) ∧
  triple D s f 0 ≤ A ∧ triple D s f 1 ≤ B+H ∧ triple D s f 2 ≤ C+H ∧
    triple D s f 1+triple D s f 2 ≤ B+C+H}

lemma sharp_one (n : ℕ) (f : ℕ → Fin 3) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    1 ≤ loadBin n (fun _ => 1) f (f i) := by
  have h := Finset.single_le_sum (s := Finset.Icc 1 n)
    (f := fun j => if f j = f i then (1:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) hi
  simpa [loadBin] using h

lemma sharp_count (n : ℕ) :
    (∑ _i ∈ Finset.Icc 1 n, (1:ℝ)) = (n:ℝ) := by
  simp [Nat.card_Icc]

theorem sharp (k : ℕ) (hk : 1 ≤ k) (h : ℝ) (hw : works k h) : 1/(2*(k:ℝ)+2) ≤ h := by
  by_contra! hh
  let D := 2*(k:ℝ)+2
  have hD : 0 < D := by unfold D; positivity
  have hsmall : h*D < 1 := (lt_div_iff₀ hD).mp hh
  let H := max 0 (h*D)
  have hH : 0 ≤ H := le_max_left _ _
  have hH' : H < 1 := max_lt zero_lt_one hsmall
  let δ := (1-H)/4
  let A := 1-δ
  let B := 1-H-δ
  let C := 2*(k:ℝ)+2*δ
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hδ : 0 < δ := by unfold δ; linarith only [hH']
  have hA : 0 ≤ A := by unfold A δ; linarith only [hH]
  have hB : 0 ≤ B := by unfold B δ; linarith only [hH']
  have hC : 2*(k:ℝ) ≤ C := by unfold C; linarith only [hδ]
  have hOk : ok D 1 A B C H := by
    refine ⟨hD,zero_lt_one,?_,hA,hB,?_,hH,?_⟩
    · unfold D
      linarith only [hk']
    · linarith only [hC,hk']
    · unfold A B C D
      ring
  have htest (n : ℕ) (hn : n ≤ 2*k-1) : test D 1 A B C H n := by
    intro x I hx _ _
    refine ⟨fun _ => 2,0,le_rfl,hH,?_,?_,?_⟩
    · simpa [loadBin, show (2:Fin 3) ≠ 0 by decide] using hA
    · simpa [loadBin, show (2:Fin 3) ≠ 1 by decide] using hB
    · have hn' : (n:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show n ≤ 2*k by omega)
      calc
        _ = ∑ i ∈ Finset.Icc 1 n, x i := by simp [loadBin]
        _ ≤ ∑ _i ∈ Finset.Icc 1 n, (1:ℝ) := Finset.sum_le_sum fun i hi => (hx i hi).2
        _ = (n:ℝ) := sharp_count n
        _ ≤ _ := by linarith only [hn',hC,hH]
  let N := 2*k+1
  have hpack : pack A B C H N (fun _ => 1) := by
    apply hw D 1 A B C H hOk (le_max_right _ _) htest N (fun _ => 1)
    · exact fun _ _ => ⟨zero_lt_one,le_rfl⟩
    · exact fun _ _ _ _ _ => le_rfl
    · intro j hj he
      have hj' : j ≤ 2*k+1 := (Finset.mem_Icc.mp hj).2
      obtain ⟨m,hm⟩ := he
      have hjr : (j:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show j ≤ 2*k by omega)
      rw [sharp_count]
      unfold D
      linarith only [hjr]
  rcases hpack with ⟨f,t,ht,ht',hf0,hf1,hf2⟩
  have hall (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : f i = 2 := by
    have hload := sharp_one N f i hi
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) (f i) with e|e|e
    · rw [e] at hload
      unfold A at hf0
      linarith only [hload,hf0,hδ]
    · rw [e] at hload
      unfold B at hf1
      linarith only [hload,hf1,ht',hδ]
    · exact e
  have hsum : loadBin N (fun _ => 1) f 2 = (N:ℝ) := by
    calc
      _ = ∑ _i ∈ Finset.Icc 1 N, (1:ℝ) := Finset.sum_congr rfl fun i hi => ite_eq_left (hall i hi)
      _ = _ := sharp_count N
  rw [hsum] at hf2
  unfold C δ N at hf2
  push_cast at hf2
  linarith only [hf2,ht,hH']

theorem cut_compact (D r A B C H : ℝ) (b : Bool) (f : Fin 3 → Fin 3) :
    IsCompact (cut D r A B C H b f) := by
  have ct (k : Fin 3) : Continuous (fun s : ℝ => triple D s f k) := by
    unfold triple
    apply continuous_finsetSum
    intro i _
    by_cases h : f i = k
    · by_cases h0 : i = 0
      · simp only [ite_eq_left h, ite_eq_left h0]
        exact continuous_id
      · simp only [ite_eq_left h, ite_eq_right h0]
        exact continuous_id.min ((continuous_const.sub continuous_id).div_const 3)
    · simp only [ite_eq_right h]
      exact continuous_const
  have hside : IsClosed {s : ℝ | if b then s ≤ D/4 else D/4 ≤ s} := by
    cases b
    · exact isClosed_Ici
    · exact isClosed_Iic
  have hle (k : Fin 3) (U : ℝ) : IsClosed {s : ℝ | triple D s f k ≤ U} :=
    isClosed_le (ct k) continuous_const
  have hsum : IsClosed {s : ℝ | triple D s f 1 + triple D s f 2 ≤ B+C+H} :=
    isClosed_le ((ct 1).add (ct 2)) continuous_const
  exact (isCompact_Icc (a := (0:ℝ)) (b := r)).inter_right
    (hside.inter ((hle 0 A).inter ((hle 1 (B+H)).inter ((hle 2 (C+H)).inter hsum))))

theorem cut_convex (D r A B C H : ℝ) (b : Bool) (f : Fin 3 → Fin 3) :
    Convex ℝ (cut D r A B C H b f) := by
  intro x hx y hy p q hp hq hpq
  rcases hx with ⟨hx, hxD, hx0, hx1, hx2, hx12⟩
  rcases hy with ⟨hy, hyD, hy0, hy1, hy2, hy12⟩
  have hD : if b then p*x+q*y ≤ D/4 else D/4 ≤ p*x+q*y := by
    cases b
    · exact convex_Ici (𝕜 := ℝ) (D/4) hxD hyD hp hq hpq
    · exact convex_Iic (𝕜 := ℝ) (D/4) hxD hyD hp hq hpq
  have hm : min (p*x+q*y) ((D-(p*x+q*y))/3) =
      p * min x ((D-x)/3) + q * min y ((D-y)/3) := by
    cases b
    · change D/4 ≤ x at hxD
      change D/4 ≤ y at hyD
      change D/4 ≤ p*x+q*y at hD
      rw [min_eq_right (show (D-(p*x+q*y))/3 ≤ p*x+q*y by linarith only [hD]),
        min_eq_right (show (D-x)/3 ≤ x by linarith only [hxD]),
        min_eq_right (show (D-y)/3 ≤ y by linarith only [hyD])]
      linarith only [congrArg (fun z => z*D) hpq]
    · change x ≤ D/4 at hxD
      change y ≤ D/4 at hyD
      change p*x+q*y ≤ D/4 at hD
      rw [min_eq_left (show p*x+q*y ≤ (D-(p*x+q*y))/3 by linarith only [hD]),
        min_eq_left (show x ≤ (D-x)/3 by linarith only [hxD]),
        min_eq_left (show y ≤ (D-y)/3 by linarith only [hyD])]
  have ht (k : Fin 3) : triple D (p*x+q*y) f k =
      p * triple D x f k + q * triple D y f k := by
    unfold triple
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : f i = k
    · by_cases hi : i = 0
      · simp only [ite_eq_left h, ite_eq_left hi]
      · simpa only [ite_eq_left h, ite_eq_right hi] using hm
    · simp [h]
  have hle {X Y U : ℝ} (hX : X ≤ U) (hY : Y ≤ U) : p*X+q*Y ≤ U := by
    calc
      _ ≤ p*U+q*U := add_le_add (mul_le_mul_of_nonneg_left hX hp)
        (mul_le_mul_of_nonneg_left hY hq)
      _ = U := by rw [← add_mul, hpq, one_mul]
  refine ⟨convex_Icc (𝕜 := ℝ) 0 r hx hy hp hq hpq, hD, ?_, ?_, ?_, ?_⟩
  · rw [smul_eq_mul, smul_eq_mul, ht]
    exact hle hx0 hy0
  · rw [smul_eq_mul, smul_eq_mul, ht]
    exact hle hx1 hy1
  · rw [smul_eq_mul, smul_eq_mul, ht]
    exact hle hx2 hy2
  · rw [smul_eq_mul, smul_eq_mul, ht, ht]
    linarith only [hle hx12 hy12]

theorem interval_cut (D r A B C H : ℝ) (b : Bool) (f : Fin 3 → Fin 3) :
    cut D r A B C H b f = ∅ ∨ ∃ a c, cut D r A B C H b f = Set.Icc a c := by
  rcases (cut D r A B C H b f).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  have hc := cut_compact D r A B C H b f
  obtain ⟨a, ha⟩ := hc.exists_isLeast h
  obtain ⟨c, hc'⟩ := hc.exists_isGreatest h
  exact Or.inr ⟨a, c, Set.Subset.antisymm (fun _ hx => ⟨ha.2 hx, hc'.2 hx⟩)
    ((cut_convex D r A B C H b f).ordConnected.out ha.1 hc'.1)⟩

noncomputable def tri_x (D s : ℝ) (i : ℕ) : ℝ :=
  if i = 1 then s else min s ((D-s)/3)

theorem tri_sum_two (x : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 2, x i) = x 1 + x 2 := by
  rw [show Finset.Icc (1 : ℕ) 2 = {1,2} by decide]
  simp

theorem tri_load (D s : ℝ) (f : ℕ → Fin 3) (k : Fin 3) :
    loadBin 3 (tri_x D s) f k = triple D s (fun i => f (i.val+1)) k := by
  unfold loadBin triple
  rw [show Finset.Icc (1 : ℕ) 3 = {1,2,3} by decide]
  simp [Fin.sum_univ_succ, tri_x]

theorem tri_pack (D r A B C H s : ℝ) (ho : ok D r A B C H)
    (hs : s ∈ Set.Ioc (0:ℝ) r) (h : test D r A B C H 3) :
    pack A B C H 3 (tri_x D s) := by
  have hpos : 0 < min s ((D-s)/3) :=
    lt_min hs.1 (by linarith only [ho.1, ho.2.2.1, hs.2])
  apply h
  · intro j _
    unfold tri_x
    split
    · exact hs
    · exact ⟨hpos, (min_le_left _ _).trans hs.2⟩
  · intro i hi j _ hij
    have hi₁ := (Finset.mem_Icc.mp hi).1
    unfold tri_x
    split_ifs <;> first | exact le_rfl | exact min_le_left _ _ | omega
  · intro j hj he
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
    obtain ⟨m, hm⟩ := he
    have hj₂ : j = 2 := by omega
    rw [hj₂, tri_sum_two]
    norm_num [tri_x]
    linarith only [min_le_right s ((D-s)/3)]

theorem tri_smaller (D s : ℝ) (n : ℕ) (hn : n ≤ 3)
    (x : ℕ → ℝ) (hpos : ∀ i, 0 ≤ tri_x D s i)
    (hle : ∀ i ∈ Finset.Icc 1 n, x i ≤ tri_x D s i)
    (f : Fin 3 → Fin 3) :
    ∃ g : ℕ → Fin 3, ∀ k, loadBin n x g k ≤ triple D s f k := by
  let g := fun i : ℕ => f ⟨(i-1) % 3, Nat.mod_lt _ (by decide)⟩
  have hg : (fun i : Fin 3 => g (i.val+1)) = f := by
    funext i
    fin_cases i <;> rfl
  refine ⟨g, fun k => ?_⟩
  calc
    loadBin n x g k ≤ loadBin n (tri_x D s) g k := by
      apply Finset.sum_le_sum
      intro i hi
      split <;> [exact hle i hi; exact le_rfl]
    _ ≤ loadBin 3 (tri_x D s) g k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hn)
      intro i _ _
      split <;> [exact hpos i; exact le_rfl]
    _ = _ := by rw [tri_load, hg]

theorem criterion (D r A B C H : ℝ) (ho : ok D r A B C H) :
    (∀ n ≤ 3, test D r A B C H n) ↔
    ∀ s ∈ Set.Icc (0:ℝ) r, ∃ b f, s ∈ cut D r A B C H b f := by
  obtain ⟨hD, hr, hDr, hA, hB, hC, hH, htotal⟩ := ho
  constructor
  · intro h s hs
    obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then s ≤ D/4 else D/4 ≤ s) := by
      rcases le_total s (D/4) with hl | hr'
      · exact ⟨true, hl⟩
      · exact ⟨false, hr'⟩
    by_cases hz : s = 0
    · refine ⟨b, fun _ => 0, hs, hb, ?_⟩
      have hm : min (0:ℝ) ((D-0)/3) = 0 := min_eq_left (by linarith)
      simp only [triple, hz, hm, ite_self, Finset.sum_const_zero]
      exact ⟨hA, by linarith, by linarith, by linarith⟩
    obtain ⟨g, t, ht, htH, h₀, h₁, h₂⟩ :=
      tri_pack D r A B C H s ⟨hD,hr,hDr,hA,hB,hC,hH,htotal⟩
        ⟨lt_of_le_of_ne hs.1 (Ne.symm hz), hs.2⟩ (h 3 le_rfl)
    rw [tri_load] at h₀ h₁ h₂
    exact ⟨b, fun i => g (i.val+1), hs, hb, h₀, by linarith, by linarith, by linarith⟩
  · intro h n hn x I hx hmono hbudget
    by_cases hz : n = 0
    · refine ⟨fun _ => 0, 0, le_rfl, hH, ?_⟩
      simp [loadBin, hz, hA, hB, add_nonneg hC hH]
    have h₁ : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hs := hx 1 h₁
    have hm : 0 ≤ min (x 1) ((D-x 1)/3) :=
      le_min hs.1.le (by linarith only [hD, hDr, hs.2])
    obtain ⟨_, f, _, _, ha, hb, hc, hbc⟩ := h (x 1) ⟨hs.1.le, hs.2⟩
    have hpos (i : ℕ) : 0 ≤ tri_x D (x 1) i := by
      unfold tri_x
      split <;> [exact hs.1.le; exact hm]
    have hle (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : x i ≤ tri_x D (x 1) i := by
      unfold tri_x
      split
      · next he => exact le_of_eq (congrArg x he)
      · next he =>
        obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
        have h₂ : 2 ∈ I := Finset.mem_Icc.mpr ⟨by decide, by omega⟩
        have ht := hbudget 2 h₂ (by decide)
        rw [tri_sum_two] at ht
        exact le_min (hmono 1 h₁ i hi hil)
          ((hmono 2 h₂ i hi (by omega)).trans (by linarith only [ht]))
    obtain ⟨g, hg⟩ := tri_smaller D (x 1) n hn x hpos hle f
    refine ⟨g, max 0 (triple D (x 1) f 1-B), le_max_left _ _, ?_, (hg 0).trans ha, ?_, ?_⟩
    · exact max_le hH (by linarith only [hb])
    · linarith only [hg 1, le_max_right (0:ℝ) (triple D (x 1) f 1-B)]
    · have hup : max 0 (triple D (x 1) f 1-B) ≤ C+H-triple D (x 1) f 2 :=
        max_le (by linarith only [hc]) (by linarith only [hbc])
      linarith only [hup, hg 2]

theorem load_sum (n : ℕ) (x : ℕ → ℝ) (f : ℕ → Fin 3) :
    loadBin n x f 0 + loadBin n x f 1 + loadBin n x f 2 = ∑ i ∈ Finset.Icc 1 n, x i := by
  unfold loadBin
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  generalize f i = k
  fin_cases k <;> norm_num

def fits (A B C H a b c : ℝ) : Prop :=
  a ≤ A ∧ b ≤ B+H ∧ c ≤ C+H ∧ b+c ≤ B+C+H

theorem realize_loads (A B C H : ℝ) (hH : 0 ≤ H) (n : ℕ) (x : ℕ → ℝ) (f : ℕ → Fin 3)
    (hf : fits A B C H (loadBin n x f 0) (loadBin n x f 1) (loadBin n x f 2)) :
    pack A B C H n x := by
  obtain ⟨ha,hb,hc,hbc⟩ := hf
  refine ⟨f,max 0 (loadBin n x f 1-B),le_max_left _ _,max_le hH (by linarith),ha,?_,?_⟩
  · linarith [le_max_right (0:ℝ) (loadBin n x f 1-B)]
  · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)

-- The two adjustable bins have joint slack at least w whenever the first
-- bin cannot take w. Their individual slacks then add to at least 2w.
theorem add_one (A B C H a b c w : ℝ) (hf : fits A B C H a b c)
    (hu : a+b+c+2*w ≤ A+B+C+H) (hw : w ≤ H) :
    ∃ j : Fin 3, fits A B C H (a + if j=0 then w else 0)
      (b + if j=1 then w else 0) (c + if j=2 then w else 0) := by
  obtain ⟨ha,hb,hc,hbc⟩ := hf
  by_cases h : a+w ≤ A
  · exact ⟨0, by simpa [fits] using And.intro h (And.intro hb (And.intro hc hbc))⟩
  by_cases h' : b+w ≤ B+H
  · refine ⟨1,?_⟩
    norm_num [fits]
    exact ⟨ha,h',hc,by linarith⟩
  · refine ⟨2,?_⟩
    norm_num [fits]
    exact ⟨ha,hb,by linarith,by linarith⟩

theorem extend (A B C H : ℝ) (n : ℕ) (x : ℕ → ℝ) (hp : pack A B C H n x)
    (hu : (∑ i ∈ Finset.Icc 1 n, x i)+2*x (n+1) ≤ A+B+C+H)
    (hw : x (n+1) ≤ H) : pack A B C H (n+1) x := by
  obtain ⟨f,t,ht,htH,ha,hb,hc⟩ := hp
  have hf : fits A B C H (loadBin n x f 0) (loadBin n x f 1) (loadBin n x f 2) :=
    ⟨ha,by linarith,by linarith,by linarith⟩
  rw [← load_sum n x f] at hu
  obtain ⟨j,hj⟩ := add_one A B C H _ _ _ _ hf hu hw
  let g := fun i => if i = n+1 then j else f i
  have hg : ∀ k, loadBin (n+1) x g k = loadBin n x f k + if j=k then x (n+1) else 0 := by
    intro k
    unfold loadBin
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (by simp [g])
    intro i hi
    have hne : i ≠ n+1 := by have := (Finset.mem_Icc.mp hi).2; omega
    simp [g,hne]
  apply realize_loads A B C H (ht.trans htH) _ _ g
  rw [hg,hg,hg]
  exact hj

theorem suffices_length (k : ℕ) (hk : 1 ≤ k) : works k (1/(2*(k:ℝ)+2)) := by
  intro D r A B C H ho hH hsmall n
  induction n with
  | zero => exact hsmall 0 (Nat.zero_le _)
  | succ n ih =>
    by_cases hlen : n+1 ≤ 2*k-1
    · exact hsmall _ hlen
    have h2k : 2*k ≤ n+1 := by omega
    intro x I hp hm he
    have hsub : Finset.Icc 1 n ⊆ I :=
      fun i hi => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans (Nat.le_succ _)⟩
    have hprev : pack A B C H n x :=
      ih x (fun i hi => hp i (hsub hi))
        (fun i hi j hj => hm i (hsub hi) j (hsub hj))
        (fun i hi => he i (hsub hi))
    have hn : n+1 ∈ I := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
    have hk' : 2*k ∈ I := Finset.mem_Icc.mpr ⟨by omega,h2k⟩
    apply extend _ _ _ _ _ _ hprev
    · rw [ho.2.2.2.2.2.2.2]
      by_cases heven : Even (n+1)
      · have hu := he _ hn heven
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)] at hu
        linarith only [hu,(hp _ hn).1]
      · have he' : Even n := by
          rw [Nat.even_iff]
          rw [Nat.even_iff] at heven
          omega
        have hn' : n ∈ I := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        linarith only [he _ hn' he',hm _ hn' _ hn (Nat.le_succ n)]
    · have hb : (∑ _i ∈ Finset.Icc 1 (2*k), x (n+1)) ≤ ∑ i ∈ Finset.Icc 1 (2*k), x i := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
        exact hm i (Finset.mem_Icc.mpr ⟨hl,hu.trans h2k⟩) _ hn (hu.trans h2k)
      have heven := he _ hk' (even_two_mul k)
      simp only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_ofNat] at hb
      have hxy : 1/(2*(k:ℝ)+2)*D = D/(2*(k:ℝ)+2) := by ring
      rw [hxy,div_le_iff₀ (by positivity : (0:ℝ) < 2*(k:ℝ)+2)] at hH
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2*(k:ℝ)+2)
      linarith only [hb,heven,hH,hm _ hk' _ hn h2k]

theorem short_test (D r A B C H : ℝ) (ho : ok D r A B C H) (hH : D/6 ≤ H) :
    (∀ n, test D r A B C H n) ↔ ∀ s ∈ Set.Icc (0:ℝ) r, ∃ b f, s ∈ cut D r A B C H b f := by
  rw [← criterion D r A B C H ho]
  constructor
  · exact fun h n _ => h n
  · intro h
    apply suffices_length 2 (by norm_num) D r A B C H ho
    · norm_num
      linarith only [hH]
    · exact h

end Adjustable

theorem Conjectures.TwinPrimes.SharpLengthForAnAdjustableThirdBin : (by
  classical
  exact
    let pack := fun (A B C H : ℝ) (n : ℕ) (x : ℕ → ℝ) =>
     ∃ (f : ℕ → Fin 3) (t : ℝ), 0 ≤ t ∧ t ≤ H ∧
     let w := fun k => ∑ i ∈ Finset.Icc 1 n, if f i=k then x i else 0
     w 0 ≤ A ∧ w 1 ≤ B+t ∧ w 2 ≤ C+H-t
    let test := fun (D r A B C H : ℝ) (n : ℕ) => ∀ x : ℕ → ℝ,
     let I := Finset.Icc 1 n
     (∀ j ∈ I, 0 < x j ∧ x j ≤ r) → (∀ i ∈ I, ∀ j ∈ I, i ≤ j → x j ≤ x i) →
     (∀ j ∈ I, Even j → (∑ i ∈ Finset.Icc 1 j, x i)+2*x j ≤ D) → pack A B C H n x
    let ok := fun D r A B C H : ℝ => 0 < D ∧ 0 < r ∧ r ≤ D/2 ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ H ∧ A+B+C+H=D
    let works := fun (k : ℕ) (h : ℝ) => ∀ D r A B C H, ok D r A B C H → h*D ≤ H →
     (∀ n ≤ 2*k-1, test D r A B C H n) → ∀ n, test D r A B C H n
    (∀ k : ℕ, 1 ≤ k → IsLeast {h | works k h} (1/(2*(k:ℝ)+2))) ∧
    ∀ D r A B C H, ok D r A B C H → D/6 ≤ H →
    let cut := fun (b : Bool) (f : Fin 3 → Fin 3) => {s : ℝ |
      s ∈ Set.Icc 0 r ∧ (if b then s ≤ D/4 else D/4 ≤ s) ∧
      let w := fun k => ∑ i : Fin 3, if f i=k then (if i=0 then s else min s ((D-s)/3)) else 0
      w 0 ≤ A ∧ w 1 ≤ B+H ∧ w 2 ≤ C+H ∧ w 1+w 2 ≤ B+C+H}
    (∀ b f, cut b f = ∅ ∨ ∃ a c, cut b f = Set.Icc a c) ∧
    ((∀ n, test D r A B C H n) ↔ ∀ s ∈ Set.Icc 0 r, ∃ b f, s ∈ cut b f)) := by
  classical
  intro pack test ok works
  constructor
  · intro k hk
    exact ⟨Adjustable.suffices_length k hk,fun h hh => Adjustable.sharp k hk h hh⟩
  · intro D r A B C H ho hH cut
    exact ⟨Adjustable.interval_cut D r A B C H,Adjustable.short_test D r A B C H ho hH⟩
