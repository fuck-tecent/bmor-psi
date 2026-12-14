import Mathlib
import Conjectures.Erdos.P837.BookHalvingFromWindowsP1
import Conjectures.Erdos.P837.BookHalvingFromWindowsP2

section
namespace ProofMesh.Node_p837_book_halving_from_windows_v1
private abbrev proofMeshFrozenType : Prop :=
  (
    (
    ∀ p : ℝ, (4 / 9 : ℝ) ≤ p → p ≤ 162 / 361 →
      ∃ (D m n : ℕ) (z : ℝ), 10 ≤ D ∧
        (let L := Finset.Icc 3 (D + 2)
         let B := insert 1 (insert 2 L)
         let V := insert 0 B
         let T := Finset.product ({0} : Finset ℕ)
             ((B.product B).filter (fun e => e.1 < e.2)) ∪
           Finset.product ({1} : Finset ℕ) (Finset.product ({2} : Finset ℕ) L)
         let b := fun j : ℕ => if j = 0 then (4 / 9 : ℚ) else (4 / 9 : ℚ) * (1 - 1 / (j : ℚ))
         let q := fun i : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then ((b m : ℚ) : ℝ)
           else if i = 2 then ((b n : ℚ) : ℝ) else ((D : ℝ) * (4 / 9)) / (D : ℝ)
         let F := fun w : ℕ → ℝ =>
           6 * T.sum (fun e => w e.1 * (w e.2.1 * w e.2.2)) + V.sum (fun i => q i * (w i)^3)
         let W := fun w : ℕ → ℝ => (∀ i ∈ V, 0 ≤ w i) ∧ V.sum w = 1
         let width := ((3 * ((D : ℚ) - 7) / (250 * (D : ℚ)^3) : ℚ) : ℝ)
         z - width ≤ p ∧ p ≤ z ∧ (∀ w, W w → F w ≤ z) ∧ ∃ w, W w ∧ F w = z)
    ) → (
    let S : Set ℝ :=
      let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
          (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
        let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
          6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
        { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
            ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
              (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
                p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
              x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
    ;
    ∀ p : ℝ, 4/9 + 2/10^6 < p → p ≤ 162/361 →
        ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S
    )
  )
section ProofMeshHelpers

/- Proof module: GraphUtils. -/
section PMCombined9

namespace P837Transfer

open P837Range P837Substitution
open scoped BigOperators Topology

theorem move_eq_moveCoeff (c : ℕ → ℝ) (i : ℕ) (d : ℝ) :
    move c i d = moveCoeff c {i} d := by
  funext j
  simp [move,moveCoeff]

theorem move_zero (c : ℕ → ℝ) (i : ℕ) : move c i 0 = c := by
  funext k
  simp [move]

theorem functional_move (R : Finset ℕ) (T : Finset (ℕ×ℕ×ℕ))
    (c w : ℕ → ℝ) (i : ℕ) (hi : i ∈ R) (d : ℝ) :
    functional R T (move c i d) w = functional R T c w + d*(w i)^3 := by
  rw [move_eq_moveCoeff, functional_moveCoeff R T c w {i}
    (Finset.singleton_subset_iff.mpr hi) 0 d, ← move_eq_moveCoeff, move_zero]
  simp

def Designated (idx : ℕ → ℕ) (r N i : ℕ) : Prop :=
  i = r ∨ ∃ j ≤ N, idx j = i

theorem reserve_ivt (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T)
    (c : ℕ → ℝ) (r : ℕ) (p ε : ℝ) (hε : 0 ≤ ε)
    (hbelow : optimum R hR T hT c ≤ p)
    (habove : p ≤ optimum R hR T hT (move c r (ε/2))) :
    ∃ u ∈ Set.Icc a (a+ε/2), optimum R hR T hT (move c r (u-a)) = p := by
  let φ (u : ℝ) := optimum R hR T hT (move c r (u-a))
  have hcont : Continuous φ := by
    apply (optimum_param_lipschitz R hR T hT (fun u => move c r (u-a)) ?_).continuous
    intro u v i _
    by_cases hi : i = r
    · subst i
      rw [move_eq,move_eq]
      have he : c r+(u-a)-(c r+(v-a)) = u-v := by ring
      rw [he]
    · rw [move_ne _ hi,move_ne _ hi,sub_self,abs_zero]
      exact abs_nonneg _
  have hlow : φ a ≤ p := by
    dsimp only [φ]
    rw [sub_self,move_zero]
    exact hbelow
  have hhi : p ≤ φ (a+ε/2) := by
    dsimp only [φ]
    rw [show a+ε/2-a=ε/2 by ring]
    exact habove
  exact intermediate_value_Icc (by linarith : a ≤ a+ε/2) hcont.continuousOn ⟨hlow,hhi⟩

end P837Transfer
end PMCombined9

/- Proof module: InitialOn. -/
section PMCombined10

namespace P837Transfer
open P837Range P837Substitution

noncomputable def zeroExtend (R : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ∈ R then c i else 0

theorem initial_on (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T) (idx : ℕ → ℕ)
    (r N : ℕ) (p : ℝ) (c : ℕ → ℝ) (x : ℝ)
    (hr : r ∈ R) (hidx : ∀ i ≤ N, idx i ∈ R)
    (hQ : optimum R hR T hT c = p) (hRes : c r = a)
    (hCur : c (idx 0) = a*(1-x))
    (hNext : ∀ i, 0 < i → i ≤ N → c (idx i) = a)
    (hfixed : ∀ i ∈ R, i ≠ idx 0 → Allowed (c i)) :
    ActiveTemplate (optimum R hR T hT) idx r N p 0 (zeroExtend R c) x := by
  have hopt := optimum_lipschitz (show (0:ℝ) ≤ 0 by norm_num)
    (isOptimum_optimum R hR T hT (zeroExtend R c)) (isOptimum_optimum R hR T hT c)
    (by intro i hi; simp [zeroExtend,hi])
  have heq : optimum R hR T hT (zeroExtend R c) = optimum R hR T hT c := by
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hopt (abs_nonneg _)))
  refine ⟨heq.trans hQ,by simpa [zeroExtend,hr] using hRes,
    by simpa [zeroExtend,hidx 0 (Nat.zero_le N)] using hCur,?_,?_⟩
  · intro i h1 h2
    simpa [zeroExtend,hidx i h2] using hNext i h1 h2
  · intro i hi
    by_cases hm : i ∈ R
    · simpa [zeroExtend,hm] using hfixed i hm hi
    · simpa [zeroExtend,hm] using allowed_zero

end P837Transfer
end PMCombined10

/- Proof module: PinnedTemplate. -/
section PMCombined11

namespace P837Transfer

theorem template_transfer_keep {W : Type*}
    (Q : (ℕ → ℝ) → ℝ) (score : (ℕ → ℝ) → W → ℝ)
    (mass : W → ℕ → ℝ)
    (idx : ℕ → ℕ) (r N : ℕ) (p ε : ℝ)
    (hmax : ∀ c, ∃ w, score c w = Q c)
    (hdom : ∀ c w, score c w ≤ Q c)
    (hmass : ∀ w i, i = r ∨ i = idx N → 0 ≤ mass w i)
    (hmove : ∀ c i d w, i = r ∨ i = idx N →
      score (move c i d) w = score c w+d*mass w i)
    (hinj : ∀ j ≤ N, ∀ i ≤ N, j ≠ i → idx j ≠ idx i)
    (hres : ∀ j ≤ N, idx j ≠ r)
    (Keep : (ℕ → ℝ) → Prop)
    (keepMove : ∀ c i d, (i = r ∨ ∃ j ≤ N, idx j = i) → Keep c → Keep (move c i d))
    (hsize : (N = 6 ∧ 1/(10:ℝ)^15 ≤ ε) ∨ (N = 33 ∧ Real.exp (-1000000000) ≤ ε))
    (initial : ∃ c x, (ActiveTemplate Q idx r N p 0 c x ∧ Keep c) ∧ 0 ≤ x ∧ x ≤ 1)
    (compensate : ∀ j < N, ∀ c x, ActiveTemplate Q idx r N p j c x → Keep c →
      0 ≤ x → x ≤ 1 →
      let d := a*upError x
      ∃ t, 0 ≤ t ∧ t ≤ κ*d ∧
        Q (move (move c (idx j) d) (idx (j+1)) (-t)) = p)
    (hRatio : ∀ c x, ActiveTemplate Q idx r N p N c x → Keep c → 0 ≤ x → x < 1 →
      ∀ w, score c w = p → mass w (idx N) ≤ κ*mass w r) :
    ∃ c, Keep c ∧ c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
      Q c ≤ p ∧ p ≤ Q (move c r (ε/2)) := by
  let A (j : ℕ) (c : ℕ → ℝ) (x : ℝ) := ActiveTemplate Q idx r N p j c x ∧ Keep c
  let F (c : ℕ → ℝ) := Keep c ∧ c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
    Q c ≤ p ∧ p ≤ Q (move c r (ε/2))
  apply finite_transfer A F N ε hsize initial
  · intro j hj c x hcK hx hx1
    obtain ⟨hc,hKeep⟩ := hcK
    let d := a*upError x
    have hcoeff := (raw_up_step hx hx1).2.2
    obtain ⟨t,ht,htκ,hM⟩ := compensate j hj c x hc hKeep hx hx1
    obtain ⟨hy,hyu,he⟩ := compensation_normalized (x := x) ht htκ
    let c' := move (move c (idx j) d) (idx (j+1)) (-t)
    have hJ : j+1 ≤ N := by omega
    have hne : idx j ≠ idx (j+1) := hinj j hj.le _ hJ (by omega)
    have hcold : c' (idx j) = beta (upIndex x) := by
      dsimp only [c']
      rw [move_ne _ hne,move_eq,hc.2.2.1]
      exact hcoeff
    have hcnew : c' (idx (j+1)) = a*(1-t/a) := by
      dsimp only [c']
      rw [move_eq,move_ne _ hne.symm,hc.2.2.2.1 _ (by omega) hJ]
      linarith only [he]
    have hcres : c' r = a := by
      dsimp only [c']
      rw [move_ne _ (hres _ hJ).symm,move_ne _ (hres _ hj.le).symm]
      exact hc.2.1
    have hKeep' : Keep c' :=
      keepMove _ _ _ (Or.inr ⟨j+1,hJ,rfl⟩)
        (keepMove _ _ _ (Or.inr ⟨j,hj.le,rfl⟩) hKeep)
    refine Or.inr ⟨c',t/a,⟨⟨hM,hcres,hcnew,?_,?_⟩,hKeep'⟩,hy,hyu⟩
    · intro i hi hiN
      dsimp only [c']
      rw [move_ne _ (hinj i hiN _ hJ (by omega)),
        move_ne _ (hinj i hiN _ hj.le (by omega))]
      exact hc.2.2.2.1 i (by omega) hiN
    · intro i hi
      by_cases hj' : i = idx j
      · subst i
        exact ⟨upIndex x,hcold⟩
      · dsimp only [c']
        rw [move_ne _ hi,move_ne _ hj']
        exact hc.2.2.2.2 _ hj'
  · intro c x hcK hx hx1 hB
    obtain ⟨hc,hKeep⟩ := hcK
    obtain ⟨w,hw⟩ := hmax c
    rw [hc.1] at hw
    let d := a*downError x
    let c' := move c (idx N) (-d)
    obtain ⟨hd,hcoeff,hgain⟩ := raw_last_step hx hx1 hB (hmass w r (Or.inl rfl)) (hRatio c x hc hKeep hx hx1 w hw)
    refine ⟨c',keepMove _ _ _ (Or.inr ⟨N,le_rfl,rfl⟩) hKeep,?_,?_,?_,?_⟩
    · exact (move_ne _ (hres _ le_rfl).symm _).trans hc.2.1
    · intro i _
      by_cases hi : i = idx N
      · subst i
        refine ⟨downIndex x,?_⟩
        dsimp only [c']
        rw [move_eq,hc.2.2.1]
        linarith only [hcoeff]
      · change Allowed (move c (idx N) (-d) i)
        rw [move_ne _ hi]
        exact hc.2.2.2.2 _ hi
    · obtain ⟨w',hw'⟩ := hmax c'
      have h := hdom c w'
      rw [hc.1] at h
      rw [← hw']
      dsimp only [c']
      rw [hmove _ _ _ _ (Or.inr rfl)]
      have h0 := mul_nonneg hd (hmass w' (idx N) (Or.inr rfl))
      nlinarith only [h,h0]
    · have h := hdom (move c' r (ε/2)) w
      dsimp only [c'] at h
      rw [hmove _ _ _ _ (Or.inl rfl),hmove _ _ _ _ (Or.inr rfl),hw] at h
      linarith only [h,hgain]

end P837Transfer
end PMCombined11

/- Proof module: ConcreteTransfer. -/
section PMCombined12


namespace P837Transfer
open P837Range P837Substitution

theorem initial_box (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T) (idx : ℕ → ℕ)
    (r N : ℕ) (p : ℝ) (c : ℕ → ℝ)
    (hmem : ∀ i, Designated idx r N i → i ∈ R)
    (hQ : optimum R hR T hT c = p) (hRes : c r = a)
    (hCur : 0 ≤ c (idx 0) ∧ c (idx 0) ≤ a)
    (hNext : ∀ i, 0 < i → i ≤ N → c (idx i) = a)
    (hfixed : ∀ i ∈ R, i ≠ idx 0 → Allowed (c i)) :
    ∃ c' x, ActiveTemplate (optimum R hR T hT) idx r N p 0 c' x ∧
      0 ≤ x ∧ x ≤ 1 := by
  have ha : 0 < a := by norm_num [a]
  let x := (a-c (idx 0))/a
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hCur.2) ha.le
  have hx1 : x ≤ 1 := (div_le_iff₀ ha).2 (by linarith only [hCur.1])
  have hCur' : c (idx 0) = a*(1-x) := by
    unfold x
    field_simp [ha.ne'] <;> ring
  exact ⟨zeroExtend R c,x,initial_on R hR T hT idx r N p c x
    (hmem r (Or.inl rfl)) (fun i hi => hmem _ (Or.inr ⟨i,hi,rfl⟩))
    hQ hRes hCur' hNext hfixed,hx,hx1⟩

end P837Transfer

namespace P837Transfer
open P837Range P837Substitution
open scoped Topology

theorem graph_template_transfer_keep (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T)
    (idx : ℕ → ℕ) (r N : ℕ) (p ε : ℝ) (hp : a < p)
    (hmem : ∀ i, Designated idx r N i → i ∈ R)
    (hinj : ∀ j ≤ N, ∀ i ≤ N, j ≠ i → idx j ≠ idx i)
    (hres : ∀ j ≤ N, idx j ≠ r)
    (Keep : (ℕ → ℝ) → Prop)
    (keepMove : ∀ c i d, Designated idx r N i → Keep c → Keep (move c i d))
    (hsize : (N = 6 ∧ 1/(10:ℝ)^15 ≤ ε) ∨ (N = 33 ∧ Real.exp (-1000000000) ≤ ε))
    (hinitial : ∃ c x, (ActiveTemplate (optimum R hR T hT) idx r N p 0 c x ∧ Keep c) ∧
      0 ≤ x ∧ x ≤ 1)
    (hratio : ∀ c, Keep c → (∀ i ∈ R, 0 ≤ c i ∧ c i ≤ a) → a < optimum R hR T hT c →
      ∀ w, Weights R w → functional R T c w = optimum R hR T hT c →
      ∀ i j, Designated idx r N i → Designated idx r N j → (w i)^3 ≤ κ*(w j)^3) :
    ∃ c, Keep c ∧ c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
      ∃ u ∈ Set.Icc a (a+ε/2), optimum R hR T hT (move c r (u-a)) = p := by
  let Q := optimum R hR T hT
  let W := {w : ℕ → ℝ // Weights R w}
  let score (c : ℕ → ℝ) (w : W) := functional R T c w.1
  let mass (w : W) (j : ℕ) := (w.1 j)^3
  have hdesign (j : ℕ) (hj : j ≤ N) : Designated idx r N (idx j) := Or.inr ⟨j,hj,rfl⟩
  have hRdes : Designated idx r N r := Or.inl rfl
  have hlocal (i : ℕ) (hi : i = r ∨ i = idx N) : Designated idx r N i := by
    rcases hi with rfl | rfl
    · exact hRdes
    · exact hdesign N le_rfl
  have hmax (c : ℕ → ℝ) : ∃ w : W, score c w = Q c := by
    obtain ⟨w,hw,he⟩ := (isOptimum_optimum R hR T hT c).2
    exact ⟨⟨w,hw⟩,he⟩
  have hdom (c : ℕ → ℝ) (w : W) : score c w ≤ Q c :=
    (isOptimum_optimum R hR T hT c).1 w.1 w.2
  have hmass (w : W) (i : ℕ) (hi : i = r ∨ i = idx N) : 0 ≤ mass w i :=
    pow_nonneg (w.2.1 i (hmem i (hlocal i hi))) 3
  have hmove (c : ℕ → ℝ) (i : ℕ) (d : ℝ) (w : W) (hi : i = r ∨ i = idx N) :
      score (move c i d) w = score c w+d*mass w i :=
    functional_move R T c w.1 i (hmem i (hlocal i hi)) d
  have hCross (j : ℕ) (hj : j < N) (c : ℕ → ℝ) (x : ℝ)
      (hA : ActiveTemplate Q idx r N p j c x) (hKeep : Keep c) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      let d := a*upError x
      ∃ t, 0 ≤ t ∧ t ≤ κ*d ∧
        Q (move (move c (idx j) d) (idx (j+1)) (-t)) = p := by
    dsimp only
    let d := a*upError x
    have hdn : 0 ≤ d := (raw_up_step hx hx1).1
    have hj1 : j+1 ≤ N := by omega
    let cc := compensate c (idx j) (idx (j+1)) d (κ*d)
    have heq : ∀ t, compensate c (idx j) (idx (j+1)) d t =
        move (move c (idx j) d) (idx (j+1)) (-t) := by
      intro t
      simp only [compensate,move_eq_moveCoeff]
    have hB (i : ℕ) (_ : i ∈ R) : 0 ≤ cc i ∧ cc i ≤ a := by
      have hh := compensation_box c (idx j) (idx (j+1))
        (hinj j hj.le _ hj1 (by omega)) x (κ*d) hx hx1
        (mul_nonneg (by norm_num [κ]) hdn) le_rfl
        hA.2.2.1 (hA.2.2.2.1 (j+1) (by omega) hj1)
        (active_coefficients Q idx r N p j c x hA hx hx1) i
      simpa only [cc,heq] using hh
    have hCK : Keep cc := by
      dsimp only [cc]
      rw [heq]
      exact keepMove _ _ _ (hdesign (j+1) hj1)
        (keepMove _ _ _ (hdesign j hj.le) hKeep)
    obtain ⟨t,ht,hot⟩ := compensation_crossing R hR T hT c
      (hmem _ (hdesign j hj.le)) (hmem _ (hdesign (j+1) hj1))
      hA.1 hp (by norm_num [κ]) hdn
      (fun w hw hwopt hgt => hratio cc hCK hB hgt w hw hwopt
        (idx j) (idx (j+1)) (hdesign j hj.le) (hdesign (j+1) hj1))
    exact ⟨t,ht.1,ht.2,by simpa only [heq] using hot⟩
  have hFinal (c : ℕ → ℝ) (x : ℝ)
      (hA : ActiveTemplate Q idx r N p N c x) (hKeep : Keep c) (hx : 0 ≤ x) (hx1 : x < 1)
      (w : W) (hw : score c w = p) :
      mass w (idx N) ≤ κ*mass w r := by
    have hQc : Q c = p := hA.1
    have hp' : a < Q c := by
      rw [hQc]
      exact hp
    have ho : score c w = Q c := hw.trans hQc.symm
    exact hratio c hKeep
      (fun i _ => active_coefficients Q idx r N p N c x hA hx hx1.le i)
      hp' w.1 w.2 ho (idx N) r (hdesign N le_rfl) hRdes
  obtain ⟨c,hKeep,hc,hfixed,hbelow,habove⟩ :=
    template_transfer_keep Q score mass idx r N p ε hmax hdom hmass hmove
      hinj hres Keep keepMove hsize hinitial hCross hFinal
  have hε : 0 ≤ ε := by
    rcases hsize with ⟨_,he⟩ | ⟨_,he⟩
    · exact (by positivity : (0:ℝ) ≤ 1/(10:ℝ)^15).trans he
    · exact (Real.exp_pos _).le.trans he
  exact ⟨c,hKeep,hc,hfixed,reserve_ivt R hR T hT c r p ε hε hbelow habove⟩

end P837Transfer

namespace P837Transfer
open P837Range P837Substitution

theorem graph_template_transfer_fixed0 (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T)
    (idx : ℕ → ℕ) (r N : ℕ) (p ε γ : ℝ) (hp : a < p)
    (hmem : ∀ i, Designated idx r N i → i ∈ R)
    (hno0 : ∀ i, Designated idx r N i → i ≠ 0)
    (hinj : ∀ j ≤ N, ∀ i ≤ N, j ≠ i → idx j ≠ idx i)
    (hres : ∀ j ≤ N, idx j ≠ r)
    (hsize : (N = 6 ∧ 1/(10:ℝ)^15 ≤ ε) ∨ (N = 33 ∧ Real.exp (-1000000000) ≤ ε))
    (hinitial : ∃ c x, (ActiveTemplate (optimum R hR T hT) idx r N p 0 c x ∧ c 0 = γ) ∧
      0 ≤ x ∧ x ≤ 1)
    (hratio : ∀ c, c 0 = γ → (∀ i ∈ R, 0 ≤ c i ∧ c i ≤ a) → a < optimum R hR T hT c →
      ∀ w, Weights R w → functional R T c w = optimum R hR T hT c →
      ∀ i j, Designated idx r N i → Designated idx r N j → (w i)^3 ≤ κ*(w j)^3) :
    ∃ c, c 0 = γ ∧ c r = a ∧ (∀ i, i ≠ r → Allowed (c i)) ∧
      ∃ u ∈ Set.Icc a (a+ε/2), optimum R hR T hT (move c r (u-a)) = p := by
  apply graph_template_transfer_keep R hR T hT idx r N p ε hp hmem hinj hres
    (fun c => c 0 = γ) ?_ hsize hinitial hratio
  intro c i d hi hc
  exact (move_ne c (hno0 i hi).symm d).trans hc

theorem initial_box_fixed0 (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T) (idx : ℕ → ℕ)
    (r N : ℕ) (p γ : ℝ) (c : ℕ → ℝ) (hR0 : 0 ∈ R)
    (hmem : ∀ i, Designated idx r N i → i ∈ R)
    (hQ : optimum R hR T hT c = p) (hRes : c r = a) (hApex : c 0 = γ)
    (hCur : 0 ≤ c (idx 0) ∧ c (idx 0) ≤ a)
    (hNext : ∀ i, 0 < i → i ≤ N → c (idx i) = a)
    (hfixed : ∀ i ∈ R, i ≠ idx 0 → Allowed (c i)) :
    ∃ c' x, (ActiveTemplate (optimum R hR T hT) idx r N p 0 c' x ∧ c' 0 = γ) ∧
      0 ≤ x ∧ x ≤ 1 := by
  have ha : 0 < a := by norm_num [a]
  let x := (a-c (idx 0))/a
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hCur.2) ha.le
  have hx1 : x ≤ 1 := (div_le_iff₀ ha).2 (by linarith only [hCur.1])
  have hCur' : c (idx 0) = a*(1-x) := by
    unfold x
    field_simp [ha.ne'] <;> ring
  refine ⟨zeroExtend R c,x,⟨initial_on R hR T hT idx r N p c x
    (hmem r (Or.inl rfl)) (fun i hi => hmem _ (Or.inr ⟨i,hi,rfl⟩))
    hQ hRes hCur' hNext hfixed, ?_⟩,hx,hx1⟩
  simpa [zeroExtend,hR0] using hApex

end P837Transfer

namespace P837Transfer
open P837Range P837Substitution

theorem allowed_mem_spectrum {x : ℝ} (h : Allowed x) : x ∈ Spectrum := by
  obtain ⟨m,rfl⟩ := h
  cases m with
  | zero =>
    simpa [beta,a] using P837Star.four_ninths_mem_spectrum
  | succ m =>
    simpa [beta,a,P837Star.level,one_div] using P837Star.star_mem_spectrum (m+1) (by omega)

theorem coefficient_transfer_spectrum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ×ℕ×ℕ)) (hT : Valid R T)
    (c : ℕ → ℝ) (r : ℕ) (u p : ℝ) (hc : c r = a)
    (hfixed : ∀ i ∈ R, i ≠ r → Allowed (c i))
    (hu : u ∈ Spectrum)
    (he : optimum R hR T hT (move c r (u-a)) = p) :
    p ∈ Spectrum := by
  have hop := isOptimum_optimum R hR T hT (move c r (u-a))
  rw [he] at hop
  apply spectrum_optimum R T _ hT _ hop
  intro i hi
  by_cases hir : i = r
  · subst i
    rw [move_eq,hc,show a+(u-a)=u by ring]
    exact hu
  · rw [move_ne _ hir]
    exact allowed_mem_spectrum (hfixed i hi hir)

end P837Transfer
end PMCombined12

/- Proof module: BookIntervalContract. -/
section PMCombined13

namespace P837BookInterval
open P837Range P837Substitution P837BookTemplate P837Transfer P837BookAudit
open P837BookRow (q1 q2)
open scoped BigOperators

def removed (j : ℕ) : Finset ℕ := Finset.Ico 3 (3+j)
noncomputable def stage (D : ℕ) (q₁ q₂ : ℝ) (j : ℕ) :=
  moveCoeff (coeff D q₁ q₂) (removed j) (-(4/9))
noncomputable def value (D : ℕ) (q₁ q₂ : ℝ) (j : ℕ) :=
  optimum (verts D) (verts_nonempty D) (book D) (valid D) (stage D q₁ q₂ j)

theorem removed_leaf {D j i : ℕ} (hj : j ≤ D) (hi : i∈removed j) : i∈leaves D := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
  exact Finset.mem_Icc.mpr ⟨hlo,by omega⟩

theorem removed_card (j : ℕ) : (removed j).card = j := by
  unfold removed
  rw [Nat.card_Ico]
  omega

theorem stage_zero (D : ℕ) (q₁ q₂ : ℝ) : stage D q₁ q₂ 0 = coeff D q₁ q₂ := by
  funext i
  simp [stage,removed,moveCoeff]

theorem stage_apex (D : ℕ) (q₁ q₂ : ℝ) (j : ℕ) : stage D q₁ q₂ j 0=0 := by
  simp [stage,removed,moveCoeff,coeff,uniform]

theorem stage_one (D : ℕ) (q₁ q₂ : ℝ) (j : ℕ) : stage D q₁ q₂ j 1=q₁ := by
  simp [stage,removed,moveCoeff,coeff,uniform]

theorem stage_two (D : ℕ) (q₁ q₂ : ℝ) (j : ℕ) : stage D q₁ q₂ j 2=q₂ := by
  simp [stage,removed,moveCoeff,coeff,uniform]

theorem stage_leaf {D j i : ℕ} (hD : 0 < D) (hi : i∈leaves D) (q₁ q₂ : ℝ) :
    stage D q₁ q₂ j i = if i∈removed j then 0 else 4/9 := by
  unfold stage moveCoeff
  rw [coeff_leaf hD hi]
  split_ifs <;> ring

theorem stage_succ (D : ℕ) (q₁ q₂ : ℝ) (j : ℕ) :
    moveCoeff (stage D q₁ q₂ j) {j+3} (-(4/9)) = stage D q₁ q₂ (j+1) := by
  funext i
  by_cases h : i=j+3
  · subst i
    have h₁ : j+3∉removed j := by simp [removed,Finset.mem_Ico]; omega
    have h₂ : j+3∈removed (j+1) := by simp [removed,Finset.mem_Ico]; omega
    simp [stage,moveCoeff,h₁,h₂]
  · have heq : i∈removed j ↔ i∈removed (j+1) := by
      simp only [removed,Finset.mem_Ico]
      omega
    simp only [stage,moveCoeff,heq,Finset.mem_singleton,if_neg h,add_zero]

theorem first_crossing (r : Row) (hD : 10 ≤ r.D) {p : ℝ} (hp : (4/9:ℝ) < p)
    (hpL : value r.D (q1 r) (q2 r) 0-(width r:ℝ) ≤ p)
    (hpU : p ≤ value r.D (q1 r) (q2 r) 0) :
    p=value r.D (q1 r) (q2 r) 0 ∨
      ∃ j < r.D-7, value r.D (q1 r) (q2 r) (j+1) ≤ p ∧ p < value r.D (q1 r) (q2 r) j := by
  let D := r.D
  let q₁ := q1 r
  let q₂ := q2 r
  let F := value D q₁ q₂
  let S := removed (D-7)
  let ℓ := (3:ℝ)/(10*(D:ℝ))
  have hD₀ : 0 < D := by dsimp [D]; omega
  have hD₁ : (D:ℝ)≠0 := by exact_mod_cast hD₀.ne'
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [S]
    rw [removed_card]
    dsimp [D]
    omega
  have hSc : S ⊆ verts D := by
    intro i hi
    unfold verts bottom
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (removed_leaf (by omega : D-7 ≤ D) hi)))
  have hWidth : (width r:ℝ)=(4/9)*((S.card:ℕ):ℝ)*ℓ^3 := by
    unfold width
    push_cast
    dsimp [S,ℓ,D]
    rw [removed_card,Nat.cast_sub (by omega : 7 ≤ r.D)]
    push_cast
    field_simp [show (r.D:ℝ)≠0 from hD₁]
    <;> ring
  have hup : ∀ w, Weights (verts D) w →
      functional (verts D) (book D) (coeff D q₁ q₂) w ≤ F 0 := by
    intro w hw
    unfold F value
    rw [stage_zero]
    exact (isOptimum_optimum (verts D) (verts_nonempty D) (book D) (valid D) (coeff D q₁ q₂)).1 w hw
  have hopt : (4/9:ℝ) < F (D-7) → ∃ w, Weights (verts D) w ∧
      F (D-7)=functional (verts D) (book D) (coeff D q₁ q₂) w -
        (4/9)*∑ i∈S,(w i)^3 ∧ ∀ i∈S, ℓ < w i := by
    intro hf
    let c := stage D q₁ q₂ (D-7)
    have hop : IsOptimum (verts D) (book D) c (F (D-7)) :=
      isOptimum_optimum _ _ _ _ _
    obtain ⟨w,hw,hval⟩ := hop.2
    have hwmax : ∀ v, Weights (verts D) v →
        functional (verts D) (book D) c v ≤ functional (verts D) (book D) c w := by
      intro v hv
      rw [hval]
      exact hop.1 v hv
    have hpw : (4/9:ℝ) < functional (verts D) (book D) c w := by rw [hval]; exact hf
    have h1 : 0 ≤ c 1 ∧ c 1 ≤ 4/9 := by
      dsimp [c]
      rw [stage_one]
      exact P837BookRow.beta_real_range r.m
    have h2 : 0 ≤ c 2 ∧ c 2 ≤ 4/9 := by
      dsimp [c]
      rw [stage_two]
      exact P837BookRow.beta_real_range r.n
    have hl (i : ℕ) (hi : i∈leaves D) : 0 ≤ c i ∧ c i ≤ 4/9 := by
      dsimp [c]
      rw [stage_leaf hD₀ hi]
      split_ifs <;> norm_num
    have hmass := (book_optimum_ratio_actual D hD c w (stage_apex _ _ _ _) h1 h2 hl hw hwmax hpw).1
    refine ⟨w,hw,?_,fun i hi => hmass i (removed_leaf (by omega : D-7 ≤ D) hi)⟩
    rw [← hval]
    dsimp [c,stage,S]
    rw [functional_moveCoeff _ _ _ _ _ hSc 0 (-(4/9))]
    have hZ : moveCoeff (coeff D q₁ q₂) (removed (D-7)) 0=coeff D q₁ q₂ := by
      funext i
      simp [moveCoeff]
    rw [hZ]
    ring
  have hwidth : F 0-(4/9)*((S.card:ℕ):ℝ)*ℓ^3 ≤ p := by rw [←hWidth]; exact hpL
  exact P837BookCrossing.first_crossing_of_mass_cost S (D-7) F
    (functional (verts D) (book D) (coeff D q₁ q₂)) (fun w i => w i)
    (Weights (verts D)) (4/9) ℓ (4/9) p hS (by norm_num)
    (by dsimp [ℓ]; positivity) hp hpU hwidth hup hopt

end P837BookInterval

namespace P837BookInterval
open P837Range P837Substitution P837BookTemplate P837Transfer P837BookAudit
open P837BookRow (q1 q2)

theorem initial_control {D j : ℕ} (hD : 10 ≤ D) (hj : j < D-7)
    (q₁ q₂ p : ℝ) (hpL : value D q₁ q₂ (j+1) ≤ p) (hpU : p < value D q₁ q₂ j) :
    ∃ c, optimum (verts D) (verts_nonempty D) (book D) (valid D) c=p ∧
      c 0=0 ∧ c 1=q₁ ∧ c 2=q₂ ∧ c (D+2)=4/9 ∧
      (∀ i∈leaves D, 0 ≤ c i ∧ c i ≤ 4/9) ∧
      ∀ i∈leaves D, i≠j+3 → c i=if i∈removed j then 0 else 4/9 := by
  have hD₀ : 0 < D := by omega
  let q (t : ℝ) := moveCoeff (stage D q₁ q₂ j) {j+3} (-t)
  let M (t : ℝ) := optimum (verts D) (verts_nonempty D) (book D) (valid D) (q t)
  have hq (t : ℝ) (i : ℕ) : q t i = stage D q₁ q₂ j i+(if i=j+3 then -t else 0) := by
    simp [q,moveCoeff]
  have h0 : M 0=value D q₁ q₂ j := by
    have hq0 : q 0=stage D q₁ q₂ j := by funext i; rw [hq]; simp
    unfold M value
    rw [hq0]
  have h1 : M (4/9)=value D q₁ q₂ (j+1) := by
    unfold M q value
    rw [stage_succ]
  have hc : Continuous M := by
    apply (optimum_param_lipschitz (verts D) (verts_nonempty D) (book D) (valid D) q ?_).continuous
    intro a b i _
    rw [hq,hq]
    by_cases hi : i=j+3
    · rw [if_pos hi,if_pos hi,show stage D q₁ q₂ j i + -a-(stage D q₁ q₂ j i + -b)=-(a-b) by ring,abs_neg]
    · simp [hi]
  obtain ⟨t,ht,hEq⟩ : ∃ t∈Set.Icc (0:ℝ) (4/9), M t=p :=
    intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 4/9) hc.continuousOn
      ⟨by simpa only [h1] using hpL,by simpa only [h0] using hpU.le⟩
  refine ⟨q t,hEq,?_,?_,?_,?_,?_,?_⟩
  · rw [hq,stage_apex,if_neg (by omega),add_zero]
  · rw [hq,stage_one,if_neg (by omega),add_zero]
  · rw [hq,stage_two,if_neg (by omega),add_zero]
  · rw [hq,if_neg (by omega),add_zero,stage_leaf hD₀ (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)]
    rw [if_neg (by simp [removed,Finset.mem_Ico]; omega)]
  · intro i hi
    rw [hq,stage_leaf hD₀ hi]
    by_cases he : i=j+3
    · have hn : i∉removed j := by simp [removed,Finset.mem_Ico]; omega
      rw [if_pos he,if_neg hn]
      exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    · rw [if_neg he,add_zero]
      split_ifs <;> norm_num
  · intro i hi hne
    rw [hq,if_neg hne,add_zero,stage_leaf hD₀ hi]

theorem allowed_row_beta (m : ℕ) : Allowed ((P837BookAudit.beta m:ℚ):ℝ) := by
  refine ⟨m,?_⟩
  by_cases hm : m=0
  · subst m
    norm_num [P837BookAudit.beta,P837BookAudit.base,P837Transfer.beta,P837Transfer.a]
  · unfold P837BookAudit.beta P837BookAudit.base P837Transfer.beta P837Transfer.a
    simp only [if_neg hm,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_ofNat,Rat.cast_one]

theorem book_interval_reduction_of_coverage (p : ℝ) (hpL : (4/9:ℝ)+2/10^6 < p) (hpU : p ≤ 162/361)
    (hcover : ∃ r : Row, 10 ≤ r.D ∧
      (let O := optimum (verts r.D) (verts_nonempty r.D) (book r.D) (valid r.D)
        (coeff r.D (q1 r) (q2 r))
       O-(width r:ℝ) ≤ p ∧ p ≤ O)) :
    ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u∈Spectrum → p∈Spectrum := by
  have hp : (4/9:ℝ) < p := by linarith only [hpL]
  obtain ⟨r,hD,hrL,hrU⟩ := hcover
  let D := r.D
  let x := q1 r
  let y := q2 r
  have hD₀ : 0 < D := by omega
  have hv0 : value D x y 0=optimum (verts D) (verts_nonempty D) (book D) (valid D) (coeff D x y) := by
    unfold value
    rw [stage_zero]
  have hx : Allowed x := allowed_row_beta r.m
  have hy : Allowed y := allowed_row_beta r.n
  rcases first_crossing r hD hp (by rw [hv0]; exact hrL) (by rw [hv0]; exact hrU)
    with he | ⟨j,hj,hjL,hjU⟩
  · refine ⟨4/9,⟨le_rfl,by linarith only [hp]⟩,?_⟩
    intro hbase
    have hSpec : ∀ i∈verts D, coeff D x y i∈Spectrum := by
      intro i hi
      simp only [verts,bottom,Finset.mem_insert] at hi
      rcases hi with rfl | rfl | rfl | hi
      · have h0 : coeff D x y 0=0 := by simp [coeff,uniform]
        rw [h0]
        exact allowed_mem_spectrum allowed_zero
      · have h1 : coeff D x y 1=x := by simp [coeff,uniform]
        rw [h1]
        exact allowed_mem_spectrum hx
      · have h2 : coeff D x y 2=y := by simp [coeff,uniform]
        rw [h2]
        exact allowed_mem_spectrum hy
      · rw [coeff_leaf hD₀ hi]
        exact hbase
    have h := spectrum_optimum (verts D) (book D) (coeff D x y) (valid D) hSpec
      (isOptimum_optimum (verts D) (verts_nonempty D) (book D) (valid D) (coeff D x y))
    rw [he,hv0]
    exact h
  · obtain ⟨c,hOpt,hC0,hC1,hC2,hCR,hbox,hfixed⟩ := initial_control hD hj x y p hjL hjU
    let idx (i : ℕ) := j+3+i
    have hDes (i : ℕ) (hi : Designated idx (D+2) 6 i) : i∈leaves D := by
      rcases hi with rfl | ⟨k,hk,rfl⟩
      · exact Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
      · apply Finset.mem_Icc.mpr
        dsimp [idx]
        omega
    have hLsub (i : ℕ) (hi : i∈leaves D) : i∈verts D := by
      unfold verts bottom
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))
    have hm (i : ℕ) (hi : Designated idx (D+2) 6 i) : i∈verts D := hLsub i (hDes i hi)
    have hn0 (i : ℕ) (hi : Designated idx (D+2) 6 i) : i≠0 := by
      have h := (Finset.mem_Icc.mp (hDes i hi)).1
      omega
    have hinj : ∀ k ≤ 6, ∀ i ≤ 6, k≠i → idx k≠idx i := by
      intro k hk i hi hn he
      dsimp [idx] at he
      omega
    have hres : ∀ k ≤ 6, idx k≠D+2 := by
      intro k hk n
      dsimp [idx] at n
      omega
    have hsz : (6=6 ∧ (1:ℝ)/(10:ℝ)^15 ≤ p-4/9) ∨
        (6=33 ∧ Real.exp (-1000000000) ≤ p-4/9) := by
      apply Or.inl
      refine ⟨rfl,?_⟩
      have h : (1:ℝ)/(10:ℝ)^15 < 2/(10:ℝ)^6 := by norm_num
      linarith only [hpL,h]
    have hcur : 0 ≤ c (idx 0) ∧ c (idx 0) ≤ P837Transfer.a := hbox _ (hDes _ (Or.inr ⟨0,by decide,rfl⟩))
    have hnext : ∀ (i : ℕ), 0 < i → i ≤ 6 → c (idx i)=P837Transfer.a := by
      intro i hi hi'
      rw [hfixed _ (hDes _ (Or.inr ⟨i,hi',rfl⟩)) (by dsimp [idx]; omega)]
      rw [if_neg (by simp [removed,Finset.mem_Ico,idx]; omega)]
      rfl
    have hf : ∀ i∈verts D, i≠idx 0 → Allowed (c i) := by
      intro i hi hn
      simp only [verts,bottom,Finset.mem_insert] at hi
      rcases hi with rfl | rfl | rfl | hi
      · rw [hC0]
        exact allowed_zero
      · rw [hC1]
        exact hx
      · rw [hC2]
        exact hy
      · rw [hfixed _ hi (by simpa [idx] using hn)]
        split_ifs
        · exact allowed_zero
        · exact allowed_base
    have init := initial_box_fixed0 (verts D) (verts_nonempty D) (book D) (valid D)
      idx (D+2) 6 p 0 c (Finset.mem_insert_self _ _) hm hOpt hCR hC0 hcur hnext hf
    have hratio :
      ∀ c, c 0=0 → (∀ i∈verts D,0 ≤ c i ∧ c i ≤ P837Transfer.a) →
        P837Transfer.a < optimum (verts D) (verts_nonempty D) (book D) (valid D) c →
        ∀ w, Weights (verts D) w → functional (verts D) (book D) c w=
          optimum (verts D) (verts_nonempty D) (book D) (valid D) c →
        ∀ i k, Designated idx (D+2) 6 i → Designated idx (D+2) 6 k →
          (w i)^3 ≤ P837Transfer.κ*(w k)^3 := by
      intro c h0 hc hp' w hw hwopt i k hi hk
      have H := isOptimum_optimum (verts D) (verts_nonempty D) (book D) (valid D) c
      have hmax : ∀ v, Weights (verts D) v →
          functional (verts D) (book D) c v ≤ functional (verts D) (book D) c w := by
        intro v hv
        rw [hwopt]
        exact H.1 v hv
      have hpw : (4/9:ℝ) < functional (verts D) (book D) c w := by rwa [hwopt]
      have H := (book_optimum_ratio_actual D hD c w h0
        (hc _ (by simp [verts,bottom])) (hc _ (by simp [verts,bottom]))
        (fun i hi => hc _ (hLsub _ hi)) hw hmax hpw).2 i (hDes _ hi) k (hDes _ hk)
      unfold P837Transfer.κ
      convert H.le using 1 <;> norm_num
    obtain ⟨q,_,hqR,hq,u,hu,heu⟩ := graph_template_transfer_fixed0
      (verts D) (verts_nonempty D) (book D) (valid D) idx (D+2) 6 p (p-4/9) 0
      hp hm hn0 hinj hres hsz init hratio
    refine ⟨u,hu,?_⟩
    intro hSpec
    exact coefficient_transfer_spectrum (verts D) (verts_nonempty D) (book D) (valid D)
      q (D+2) u p hqR (fun i _ hi => hq i hi) hSpec heu

end P837BookInterval


end PMCombined13

/- Proof module: BookReductionLeaf. -/
section PMCombined14

namespace PM837BookSplit

abbrev Coverage : Prop :=
∀ p : ℝ, (4 / 9 : ℝ) ≤ p → p ≤ 162 / 361 →
  ∃ (D m n : ℕ) (z : ℝ), 10 ≤ D ∧
    (let L := Finset.Icc 3 (D + 2)
     let B := insert 1 (insert 2 L)
     let V := insert 0 B
     let T := Finset.product ({0} : Finset ℕ)
         ((B.product B).filter (fun e => e.1 < e.2)) ∪
       Finset.product ({1} : Finset ℕ) (Finset.product ({2} : Finset ℕ) L)
     let b := fun j : ℕ => if j = 0 then (4 / 9 : ℚ) else (4 / 9 : ℚ) * (1 - 1 / (j : ℚ))
     let q := fun i : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then ((b m : ℚ) : ℝ)
       else if i = 2 then ((b n : ℚ) : ℝ) else ((D : ℝ) * (4 / 9)) / (D : ℝ)
     let F := fun w : ℕ → ℝ =>
       6 * T.sum (fun e => w e.1 * (w e.2.1 * w e.2.2)) + V.sum (fun i => q i * (w i)^3)
     let W := fun w : ℕ → ℝ => (∀ i ∈ V, 0 ≤ w i) ∧ V.sum w = 1
     let width := ((3 * ((D : ℚ) - 7) / (250 * (D : ℚ)^3) : ℚ) : ℝ)
     z - width ≤ p ∧ p ≤ z ∧ (∀ w, W w → F w ≤ z) ∧ ∃ w, W w ∧ F w = z)

abbrev Halving : Prop :=

let S : Set ℝ :=
  let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
      (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
    let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
      6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
    { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
        ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
          (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
            p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
          x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
;
∀ p : ℝ, 4/9 + 2/10^6 < p → p ≤ 162/361 →
    ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S

open P837Substitution P837BookTemplate
open P837BookAudit (Row width)
open P837BookRow (q1 q2)

theorem halving_from_windows : Coverage → Halving := by
  intro hc p hpL hpU
  apply P837BookInterval.book_interval_reduction_of_coverage p hpL hpU
  have hp : (4 / 9 : ℝ) ≤ p := by linarith only [hpL]
  obtain ⟨D,m,n,z,hD,hL,hU,hmax,hw⟩ := hc p hp hpU
  let r : Row := ⟨D,m,n,0,0,0,0⟩
  have hopt : IsOptimum (verts D) (book D) (coeff D (q1 r) (q2 r)) z := ⟨hmax,hw⟩
  let o := optimum (verts D) (verts_nonempty D) (book D) (valid D) (coeff D (q1 r) (q2 r))
  have ho : IsOptimum (verts D) (book D) (coeff D (q1 r) (q2 r)) o :=
    isOptimum_optimum _ _ _ _ _
  have hEq : o = z := by
    obtain ⟨u,hu,huEq⟩ := ho.2
    obtain ⟨v,hv,hvEq⟩ := hopt.2
    exact le_antisymm (huEq ▸ hopt.1 u hu) (hvEq ▸ ho.1 v hv)
  refine ⟨r,hD,?_⟩
  change o - (width r : ℝ) ≤ p ∧ p ≤ o
  rw [hEq]
  exact ⟨hL,hU⟩

end PM837BookSplit
end PMCombined14

theorem goal : (
  (
  ∀ p : ℝ, (4 / 9 : ℝ) ≤ p → p ≤ 162 / 361 →
    ∃ (D m n : ℕ) (z : ℝ), 10 ≤ D ∧
      (let L := Finset.Icc 3 (D + 2)
       let B := insert 1 (insert 2 L)
       let V := insert 0 B
       let T := Finset.product ({0} : Finset ℕ)
           ((B.product B).filter (fun e => e.1 < e.2)) ∪
         Finset.product ({1} : Finset ℕ) (Finset.product ({2} : Finset ℕ) L)
       let b := fun j : ℕ => if j = 0 then (4 / 9 : ℚ) else (4 / 9 : ℚ) * (1 - 1 / (j : ℚ))
       let q := fun i : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then ((b m : ℚ) : ℝ)
         else if i = 2 then ((b n : ℚ) : ℝ) else ((D : ℝ) * (4 / 9)) / (D : ℝ)
       let F := fun w : ℕ → ℝ =>
         6 * T.sum (fun e => w e.1 * (w e.2.1 * w e.2.2)) + V.sum (fun i => q i * (w i)^3)
       let W := fun w : ℕ → ℝ => (∀ i ∈ V, 0 ≤ w i) ∧ V.sum w = 1
       let width := ((3 * ((D : ℚ) - 7) / (250 * (D : ℚ)^3) : ℚ) : ℝ)
       z - width ≤ p ∧ p ≤ z ∧ (∀ w, W w → F w ≤ z) ∧ ∃ w, W w ∧ F w = z)
  ) → (
  let S : Set ℝ :=
    let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
        (∀ i ∈ R, 0 ≤ w i) ∧ R.sum w = 1
      let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
        6 * T.sum (fun p => w p.1 * (w p.2.1 * w p.2.2))
      { x | 0 ≤ x ∧ ∀ η > (0 : ℝ),
          ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
            (∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
              p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R) ∧ weights R w ∧
            x - η < cubic T w ∧ ∀ u, weights R u → cubic T u ≤ x }
  ;
  ∀ p : ℝ, 4/9 + 2/10^6 < p → p ≤ 162/361 →
      ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+(p-4/9)/2), u ∈ S → p ∈ S
  )
) :=
  by
    exact PM837BookSplit.halving_from_windows

end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p837_book_halving_from_windows_v1
end
