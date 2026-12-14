import Mathlib

theorem Conjectures.TwinPrimes.EvenPrefixUniversalThreeSlotCriterion : (by
  classical
  exact
    ∀ a r : ℝ, 0 < a → a ≤ 1/5 → 0 ≤ r → r ≤ 1/3 →
    let u := min a (3/20)
    let good := ∀ (n : ℕ) (v : ℕ → ℝ),
     let I := Finset.Icc 1 n
     (∀ j ∈ I, 0 < v j ∧ v j < a) →
     (∀ i ∈ I, ∀ j ∈ I, i ≤ j → v j ≤ v i) →
     (∀ j ∈ I, Even j → (∑ i ∈ Finset.Icc 1 j, v i)+2*v j ≤ 3/5) →
     ∃ f : ℕ → Fin 3, let w := fun k => ∑ i ∈ I, if f i=k then v i else 0
     w 0 ≤ r ∧ 2*r+w 1+2*w 2 ≤ 1 ∧ 2*r+5*w 1+2*w 2 ≤ 2
    (good ↔ r ∉ Set.Ioo (2/5-2*u) u ∪ Set.Ioo (2/5-u) (2*u))) := by
  classical
  intro a r ha ha' hr hr'
  let u := min a (3/20 : ℝ)
  have ua : u ≤ a := min_le_left _ _
  have ub : u ≤ 3/20 := min_le_right _ _
  have ic : ∀ j : ℕ, Finset.Icc 1 (j+1) = insert (j+1) (Finset.Icc 1 j) := by
    intro j
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have topOut (j : ℕ) : j+1 ∉ Finset.Icc 1 j := by simp
  have emptyI : Finset.Icc (1 : ℕ) 0 = ∅ := Finset.Icc_eq_empty_of_lt (by decide)
  have ne01 : (0 : Fin 3) ≠ 1 := by decide
  have ne02 : (0 : Fin 3) ≠ 2 := by decide
  have ne12 : (1 : Fin 3) ≠ 2 := by decide
  have ss (v : ℕ → ℝ) (j : ℕ) :
      (∑ i ∈ Finset.Icc 1 (j+1), v i) = (∑ i ∈ Finset.Icc 1 j, v i) + v (j+1) := by
    rw [ic j, Finset.sum_insert (topOut j), add_comm]
  let L := fun (v : ℕ → ℝ) (j : ℕ) (f : ℕ → Fin 3) (k : Fin 3) =>
    ∑ i ∈ Finset.Icc 1 j, if f i = k then v i else 0
  have total (v : ℕ → ℝ) (j : ℕ) (f : ℕ → Fin 3) :
      L v j f 0 + L v j f 1 + L v j f 2 = ∑ i ∈ Finset.Icc 1 j, v i := by
    unfold L
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    generalize f i = k
    have casesK : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
    rcases casesK k with h | h | h <;> rw [h] <;>
      simp [ne01,ne02,ne12,Ne.symm ne01,Ne.symm ne02,Ne.symm ne12]
  dsimp only
  constructor
  · intro good hbad
    change r ∈ Set.Ioo (2/5-2*u) u ∪ Set.Ioo (2/5-u) (2*u) at hbad
    obtain ⟨t, e, he, ht, hta, htu, hsep, hgap⟩ :
        ∃ t e : ℝ, 0 < e ∧ 0 < t ∧ t < a ∧ t ≤ 3/20 ∧ 4/15 + 2*e < 2*t ∧
          ((r < t ∧ 2/5-r+3*e < 2*t) ∨ (r < 2*t ∧ 2/5-r+3*e < t)) := by
      rcases hbad with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · let d := min (r-(2/5-2*u)) (u-r)
        have hd : 0 < d := lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)
        have h₃ : d ≤ r-(2/5-2*u) := min_le_left _ _
        have h₄ : d ≤ u-r := min_le_right _ _
        refine ⟨u-d/100, d/100, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩ <;>
          linarith only [hd,h₃,h₄,ua,ub]
      · let d := min (r-(2/5-u)) (2*u-r)
        have hd : 0 < d := lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)
        have h₃ : d ≤ r-(2/5-u) := min_le_left _ _
        have h₄ : d ≤ 2*u-r := min_le_right _ _
        refine ⟨u-d/100, d/100, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;>
          linarith only [hd,h₃,h₄,ua,ub]
    obtain ⟨m, hm⟩ := exists_nat_gt ((3/5-3*t)/e)
    let n := m+4
    have hn : 4 ≤ n := by unfold n; omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    let b := (3/5-3*t)/(n : ℝ)
    have bp : 0 < b := div_pos (by linarith only [htu]) hn'
    have be : b < e := by
      apply (div_lt_iff₀ hn').mpr
      have hm' : (m : ℝ) < n := by exact_mod_cast (show m < n by omega)
      have := (div_lt_iff₀ he).mp (hm.trans hm')
      linarith only [this]
    have bt : b < t := by linarith only [be,hsep]
    let v := fun i : ℕ => if i ≤ 3 then t else b
    have sv (j : ℕ) (hj : 3 ≤ j) :
        (∑ i ∈ Finset.Icc 1 j, v i) = 3*t+((j : ℝ)-3)*b := by
      induction j, hj using Nat.le_induction with
      | base =>
        rw [ss v 2, ss v 1, ss v 0]
        norm_num [v,emptyI]
        ring
      | succ j hj ih =>
        rw [ss v j, ih, show v (j+1) = b from ite_eq_right (by omega)]
        push_cast
        ring
    have bn : (n : ℝ)*b = 3/5-3*t := by
      unfold b
      rw [mul_comm, div_mul_cancel₀ _ hn'.ne']
    have vp (i : ℕ) : 0 < v i ∧ v i < a := by
      unfold v
      split
      · exact ⟨ht,hta⟩
      · exact ⟨bp,bt.trans hta⟩
    obtain ⟨f, hx, hy, hz⟩ := good n v (fun i _ => vp i) (by
      intro i _ j _ hij
      unfold v
      split_ifs <;> first | exact le_rfl | exact bt.le | omega) (by
      intro j hj hjev
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
      obtain ⟨k,hk⟩ := hjev
      by_cases h : j = 2
      · rw [h, ss v 1, ss v 0, emptyI, Finset.sum_empty]
        norm_num [v]
        linarith only [htu]
      · have hj₄ : 4 ≤ j := by omega
        rw [sv j (by omega), show v j = b from ite_eq_right (by omega), sub_mul]
        have hle : (j : ℝ) ≤ n := by exact_mod_cast hj₂
        linarith only [mul_le_mul_of_nonneg_right hle bp.le, bn, bp])
    change L v n f 0 ≤ r at hx
    change 2*r+L v n f 1+2*L v n f 2 ≤ 1 at hy
    change 2*r+5*L v n f 1+2*L v n f 2 ≤ 2 at hz
    have st := total v n f
    rw [sv n (by omega), sub_mul] at st
    have yb : L v n f 1 < 2*t := by linarith only [hx,hz,st,bn,be,hsep]
    have zb : L v n f 2 ≤ 2/5-r+3*e := by linarith only [hx,hy,st,bn,be]
    have small (k : Fin 3) : L v 3 f k ≤ L v n f k := by
      unfold L
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
          (Finset.mem_Icc.mp hi).2.trans (by omega)⟩
      · intro i _ _
        split
        · exact (vp i).1.le
        · exact le_rfl
    have disc (k : Fin 3) : L v 3 f k = 0 ∨ L v 3 f k = t ∨ 2*t ≤ L v 3 f k := by
      have tri : Finset.Icc (1 : ℕ) 3 = {1,2,3} := by
        ext i
        simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
        omega
      have val : L v 3 f k = (if f 1 = k then t else 0) +
          ((if f 2 = k then t else 0) + (if f 3 = k then t else 0)) := by
        unfold L
        have h₁ : (1 : ℕ) ∉ ({2,3} : Finset ℕ) := by simp
        have h₂ : (2 : ℕ) ∉ ({3} : Finset ℕ) := by simp
        rw [tri, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
        norm_num [v]
      rw [val]
      split_ifs <;> first
        | left; ring1
        | right; left; ring1
        | right; right; linarith only [ht]
    have cap1 (k : Fin 3) (h : L v n f k < t) : L v 3 f k = 0 := by
      rcases disc k with h' | h' | h'
      · exact h'
      · linarith only [small k,h,h']
      · linarith only [small k,h,h',ht]
    have cap2 (k : Fin 3) (h : L v n f k < 2*t) : L v 3 f k ≤ t := by
      rcases disc k with h' | h' | h' <;> linarith only [small k,h,h',ht]
    have sy := cap2 1 yb
    have s3 := total v 3 f
    rw [sv 3 le_rfl] at s3
    norm_num at s3
    rcases hgap with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have sx := cap1 0 (hx.trans_lt h₁)
      have sz := cap2 2 (zb.trans_lt h₂)
      linarith only [sx,sy,sz,s3,ht]
    · have sx := cap2 0 (hx.trans_lt h₁)
      have sz := cap1 2 (zb.trans_lt h₂)
      linarith only [sx,sy,sz,s3,ht]
  · intro hout n v hv hm he
    change r ∉ Set.Ioo (2/5-2*u) u ∪ Set.Ioo (2/5-u) (2*u) at hout
    let b := fun i : ℕ => if i ≤ n then v i else 0
    let S := fun j : ℕ => ∑ i ∈ Finset.Icc 1 j, b i
    have s0 : S 0 = 0 := by simp [S]
    have step (j : ℕ) : S (j+1) = S j + b (j+1) := ss b j
    have pos (i : ℕ) (hi : 1 ≤ i) : 0 ≤ b i := by
      unfold b
      split
      · rename_i h
        exact (hv i (Finset.mem_Icc.mpr ⟨hi,h⟩)).1.le
      · exact le_rfl
    have mono (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : b j ≤ b i := by
      by_cases h : j ≤ n
      · have hi' := hij.trans h
        simpa only [b, ite_eq_left h, ite_eq_left hi'] using
          hm i (Finset.mem_Icc.mpr ⟨hi,hi'⟩) j (Finset.mem_Icc.mpr ⟨hi.trans hij,h⟩) hij
      · rw [show b j = 0 from ite_eq_right h]
        exact pos i hi
    have evenBd (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) (hj'' : Even j) :
        S j + 2*b j ≤ 3/5 := by
      have seq : S j = ∑ i ∈ Finset.Icc 1 j, v i := by
        unfold S
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_left ((Finset.mem_Icc.mp hi).2.trans hj')
      rw [seq, show b j = v j from ite_eq_left hj']
      exact he j (Finset.mem_Icc.mpr ⟨hj,hj'⟩) hj''
    have ba : b 1 ≤ a := by
      unfold b
      split
      · rename_i h
        exact (hv 1 (Finset.mem_Icc.mpr ⟨le_rfl,h⟩)).2.le
      · exact ha.le
    have B (j : ℕ) : S j + 2*b (j+1) ≤ 3/5 := by
      induction j with
      | zero =>
        rw [s0]
        change 0 + 2*b 1 ≤ 3/5
        linarith only [ba,ha']
      | succ j ih =>
        by_cases hj : j+1 ≤ n
        · by_cases ev : Even (j+1)
          · linarith only [evenBd (j+1) (by omega) hj ev, mono (j+1) (j+1+1) (by omega) (by omega)]
          · by_cases hj' : j+1+1 ≤ n
            · have ev' : Even (j+1+1) := by
                rw [Nat.even_iff] at ev ⊢
                omega
              have h := evenBd (j+1+1) (by omega) hj' ev'
              rw [step (j+1)] at h
              linarith only [h,pos (j+1+1) (by omega)]
            · rw [step j, show b (j+1+1) = 0 from ite_eq_right hj']
              linarith only [ih,pos (j+1) (by omega)]
        · rw [step j]
          linarith only [ih,show b (j+1) = 0 from ite_eq_right hj,
            show b (j+1+1) = 0 from ite_eq_right (by omega)]
    have E (j : ℕ) (h : Even (j+1)) : S (j+1) + 2*b (j+1) ≤ 3/5 := by
      by_cases hj : j+1 ≤ n
      · exact evenBd (j+1) (by omega) hj h
      · rw [step j]
        linarith only [B j,show b (j+1) = 0 from ite_eq_right hj]
    let P := fun (j : ℕ) (x y z : ℝ) =>
      ∃ f : ℕ → Fin 3, L b j f 0 = x ∧ L b j f 1 = y ∧ L b j f 2 = z
    have init : P 0 0 0 0 := by
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> simp [L]
    have add {j : ℕ} {x y z : ℝ} (p : P j x y z) :
        P (j+1) (x+b (j+1)) y z ∧ P (j+1) x (y+b (j+1)) z ∧
        P (j+1) x y (z+b (j+1)) := by
      obtain ⟨f,hx,hy,hz⟩ := p
      let g := fun (k : Fin 3) (i : ℕ) => if i = j+1 then k else f i
      have eq (k l : Fin 3) : L b (j+1) (g k) l =
          L b j f l + (if k = l then b (j+1) else 0) := by
        unfold L
        rw [ic j, Finset.sum_insert (topOut j), add_comm]
        refine congrArg₂ (fun x y : ℝ => x+y) ?_ ?_
        · apply Finset.sum_congr rfl
          intro i hi
          have ne : i ≠ j+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
          simp only [g,ite_eq_right ne]
        · simp [g]
      refine ⟨⟨g 0, ?_, ?_, ?_⟩, ⟨g 1, ?_, ?_, ?_⟩, ⟨g 2, ?_, ?_, ?_⟩⟩ <;>
        simp [eq,hx,hy,hz,ne01,ne02,ne12,Ne.symm ne01,Ne.symm ne02,Ne.symm ne12]
    let ready := fun (j : ℕ) (y z : ℝ) =>
      (y < 1/5 ∧ r+z ≤ 2/5 ∧ y+b (j+1) ≤ 4/15 ∧ (2/15 ≤ y ∨ 2*b (j+1) ≤ y)) ∨
      (1/5 ≤ y ∧ y ≤ 4/15 ∧ 2*r+y+2*z ≤ 1 ∧ 2*r+5*y+2*z ≤ 2)
    have grow {j : ℕ} {x y z : ℝ} (p : P j x y z) (hx : x ≤ r) (h : ready j y z) :
        ∃ X Y Z, P (j+1) X Y Z ∧ X ≤ r ∧ ready (j+1) Y Z := by
      have hsum : x+y+z+2*b (j+1) ≤ 3/5 := by
        obtain ⟨f,h₁,h₂,h₃⟩ := p
        have ht := total b j f
        rw [h₁,h₂,h₃] at ht
        rw [ht]
        exact B j
      have hmon := mono (j+1) (j+1+1) (by omega) (by omega)
      by_cases fit : x+b (j+1) ≤ r
      · refine ⟨_,_,_,(add p).1,fit,?_⟩
        rcases h with ⟨h₁,h₂,h₃,h₄⟩ | h
        · refine Or.inl ⟨h₁,h₂,by linarith only [h₃,hmon],?_⟩
          rcases h₄ with h₄ | h₄
          · exact Or.inl h₄
          · exact Or.inr (by linarith only [h₄,hmon])
        · exact Or.inr h
      · rcases h with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
        · refine ⟨_,_,_,(add p).2.1,hx,?_⟩
          by_cases lo : y+b (j+1) < 1/5
          · have tiny : b (j+1) ≤ 1/15 := by
              rcases h₄ with h₄ | h₄ <;> linarith only [lo,h₄]
            refine Or.inl ⟨lo,h₂,by linarith only [tiny,hmon,lo],?_⟩
            rcases h₄ with h₄ | h₄
            · exact Or.inl (by linarith only [h₄,pos (j+1) (by omega)])
            · exact Or.inr (by linarith only [h₄,hmon,pos (j+1) (by omega)])
          · exact Or.inr ⟨le_of_not_gt lo,h₃,by linarith only [fit,hsum,lo],
              by linarith only [fit,hsum,h₃]⟩
        · exact ⟨_,_,_,(add p).2.2,hx,Or.inr ⟨h₁,h₂,
            by linarith only [fit,hsum,h₁],by linarith only [fit,hsum,h₂]⟩⟩
    let goal := ∃ f : ℕ → Fin 3, L v n f 0 ≤ r ∧
      2*r+L v n f 1+2*L v n f 2 ≤ 1 ∧ 2*r+5*L v n f 1+2*L v n f 2 ≤ 2
    change goal
    have finish {j : ℕ} {x y z : ℝ} (p : P j x y z) (hx : x ≤ r) (h : ready j y z) :
        goal := by
      have extendPack (m : ℕ) : ∃ X Y Z, P (j+m) X Y Z ∧ X ≤ r ∧ ready (j+m) Y Z := by
        induction m with
        | zero => exact ⟨x,y,z,p,hx,h⟩
        | succ m ih =>
          obtain ⟨X,Y,Z,q,hX,hq⟩ := ih
          exact grow q hX hq
      obtain ⟨X,Y,Z,⟨f,fx,fy,fz⟩,hX,hq⟩ := extendPack n
      have eq (k : Fin 3) : L v n f k = L b (j+n) f k := by
        calc
          L v n f k = L b n f k := by
            unfold L
            apply Finset.sum_congr rfl
            intro i hi
            simp only [b, ite_eq_left (Finset.mem_Icc.mp hi).2]
          _ = L b (j+n) f k := by
            unfold L
            apply Finset.sum_subset
            · intro i hi
              obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
              exact Finset.mem_Icc.mpr ⟨hi₁, by omega⟩
            · intro i hi hn
              have hni : ¬ i ≤ n := fun hle => hn (Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp hi).1,hle⟩)
              simp [b,hni]
      refine ⟨f,?_⟩
      rw [eq 0,eq 1,eq 2,fx,fy,fz]
      rcases hq with ⟨h₁,h₂,_,_⟩ | ⟨_,_,h₃,h₄⟩
      · exact ⟨hX,by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩
      · exact ⟨hX,h₃,h₄⟩
    have put {j : ℕ} {x y z : ℝ} (p : P j x y z) (hx : x ≤ r) (hz : r+z ≤ 2/5)
        (room : x+z+2*b (j+1) ≤ 2/5) :
        ∃ X Z, P (j+1) X y Z ∧ X ≤ r ∧ r+Z ≤ 2/5 ∧ X+Z = x+z+b (j+1) := by
      by_cases h : x+b (j+1) ≤ r
      · exact ⟨_,_,(add p).1,h,hz,by ring⟩
      · exact ⟨_,_,(add p).2.2,hx,by linarith only [room,h],by ring⟩
    have b21 : b 2 ≤ b 1 := mono 1 2 (by decide) (by decide)
    have b32 : b 3 ≤ b 2 := mono 2 3 (by decide) (by decide)
    have b43 : b 4 ≤ b 3 := mono 3 4 (by decide) (by decide)
    have b54 : b 5 ≤ b 4 := mono 4 5 (by decide) (by decide)
    have b65 : b 6 ≤ b 5 := mono 5 6 (by decide) (by decide)
    have b3p := pos 3 (by decide)
    have b4p := pos 4 (by decide)
    have h2 : b 1 + 3*b 2 ≤ 3/5 := by
      have h := E 1 ⟨1,rfl⟩
      rw [step 1, step 0, s0] at h
      change 0+b 1+b 2+2*b 2 ≤ 3/5 at h
      linarith only [h]
    have h4 : b 1+b 2+b 3+3*b 4 ≤ 3/5 := by
      have h := E 3 ⟨2,rfl⟩
      rw [step 3,step 2,step 1,step 0,s0] at h
      change 0+b 1+b 2+b 3+b 4+2*b 4 ≤ 3/5 at h
      linarith only [h]
    have h6 : b 1+b 2+6*b 6 ≤ 3/5 := by
      have h := E 5 ⟨3,rfl⟩
      rw [step 5,step 4,step 3,step 2,step 1,step 0,s0] at h
      change 0+b 1+b 2+b 3+b 4+b 5+b 6+2*b 6 ≤ 3/5 at h
      linarith only [h,b43,b54,b65]
    have z0 : r+0 ≤ 2/5 := by linarith only [hr']
    have y1 : P 1 0 (b 1) 0 := by
      simpa only [zero_add] using (add init).2.1
    by_cases pair : b 1+b 2 ≤ 4/15
    · have y2 : P 2 0 (b 1+b 2) 0 := (add y1).2.1
      by_cases low : b 1+b 2 < 1/5
      · obtain ⟨x₃,z₃,p₃,hx₃,hz₃,e₃⟩ := put y2 hr z0 (by
          change 0+0+2*b 3 ≤ 2/5
          linarith only [low,b21,b32,b3p])
        obtain ⟨x₄,z₄,p₄,hx₄,hz₄,e₄⟩ := put p₃ hx₃ hz₃ (by
          change x₃+z₃+2*b 4 ≤ 2/5
          change x₃+z₃ = 0+0+b 3 at e₃
          linarith only [low,b21,b32,b43,e₃,b4p])
        obtain ⟨x₅,z₅,p₅,hx₅,hz₅,e₅⟩ := put p₄ hx₄ hz₄ (by
          change x₄+z₄+2*b 5 ≤ 2/5
          change x₃+z₃ = 0+0+b 3 at e₃
          change x₄+z₄ = x₃+z₃+b 4 at e₄
          linarith only [low,b21,b32,b43,b54,e₃,e₄])
        apply finish p₅ hx₅
        left
        refine ⟨low,hz₅,?_,Or.inr ?_⟩
        · change b 1+b 2+b 6 ≤ 4/15
          linarith only [low,h6]
        · change 2*b 6 ≤ b 1+b 2
          linarith only [b21,b32,b43,b54,b65]
      · exact finish y2 hr (Or.inr ⟨le_of_not_gt low,pair,
          by linarith only [pair,hr'],by linarith only [pair,hr']⟩)
    · have large : 2/15 ≤ b 1 := by linarith only [b21,pair]
      by_cases four : b 1+b 4 ≤ 4/15
      · have last {x z : ℝ} (p : P 3 x (b 1) z) (hx : x ≤ r) (hz : r+z ≤ 2/5) :
            goal := by
          by_cases h : b 1 < 1/5
          · exact finish p hx (Or.inl ⟨h,hz,four,Or.inl large⟩)
          · exact finish p hx (Or.inr ⟨le_of_not_gt h,by linarith only [ba,ha'],
              by linarith only [ba,ha',hz],by linarith only [ba,ha',hz]⟩)
        have q : b 2 ≤ u := le_min (b21.trans ba) (by linarith only [h2,b21])
        by_cases h : r < u
        · have h' : r ≤ 2/5-2*u := le_of_not_gt fun hh => hout (Or.inl ⟨hh,h⟩)
          have p : P 3 0 (b 1) (b 2+b 3) := by
            have p' : P 2 0 (b 1) (b 2) := by
              simpa only [zero_add] using (add y1).2.2
            exact (add p').2.2
          exact last p hr (by linarith only [h',q,b32])
        · have p : P 2 (b 2) (b 1) 0 := by
            simpa only [zero_add] using (add y1).1
          by_cases h' : r < 2*u
          · have h'' : r ≤ 2/5-u := le_of_not_gt fun hh => hout (Or.inr ⟨hh,h'⟩)
            have p' : P 3 (b 2) (b 1) (b 3) := by
              simpa only [zero_add] using (add p).2.2
            exact last p' (by linarith only [q,h]) (by linarith only [q,b32,h''])
          · have p' : P 3 (b 2+b 3) (b 1) 0 := (add p).1
            exact last p' (by linarith only [q,b32,h']) z0
      · obtain ⟨x,z,p,hx,hz,_⟩ := put init hr z0 (by
          change 0+0+2*b 1 ≤ 2/5
          linarith only [ba,ha'])
        have p₂ : P 2 x (b 2) z := by
          simpa only [zero_add] using (add p).2.1
        have p₃ : P 3 x (b 2+b 3) z := (add p₂).2.1
        exact finish p₃ hx (Or.inl ⟨by linarith only [h4,four,ba,ha'],hz,
          by change b 2+b 3+b 4 ≤ 4/15; linarith only [h4,four,ba,ha'],
          Or.inr (by change 2*b 4 ≤ b 2+b 3; linarith only [b32,b43])⟩)
