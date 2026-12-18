import Conjectures.BenGreen.OrchardDensity.Proof01A

noncomputable section
section
namespace Erdos101OrderedGrid
open scoped Classical
variable {ι : Type*}

lemma good_per_cell {ι : Type*} (A : Finset ι) (graphs : ι → Finset Pos) {n k r M : ℕ}
    (hk : 0 < k) (hg : ∀ i ∈ A, graphs i ⊆ grid n)
    (hm : ∀ T : Finset Pos, T.card = r → (A.filter (fun i => T ⊆ graphs i)).card ≤ M) (c : Pos) :
    (A.filter (fun i => c ∈ good (graphs i) k r)).card ≤ k^(2*r)*M := by
  classical
  let P := fiber (grid n) k c
  let samples := P.powersetCard r
  have hsub : A.filter (fun i => c ∈ good (graphs i) k r) ⊆
      samples.biUnion (fun T => A.filter (fun i => T ⊆ graphs i)) := by
    intro i hi
    obtain ⟨hiA,hgood⟩ := Finset.mem_filter.mp hi
    obtain ⟨T,hT,hsize⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hgood).2
    have hTP : T ⊆ P := hT.trans (Finset.filter_subset_filter _ (hg i hiA))
    exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_powersetCard.mpr ⟨hTP,hsize⟩,
      Finset.mem_filter.mpr ⟨hiA,hT.trans (Finset.filter_subset ..)⟩⟩
  have hnum : samples.card ≤ k^(2*r) := calc
    samples.card = P.card.choose r := Finset.card_powersetCard ..
    _ ≤ P.card^r := Nat.choose_le_pow ..
    _ ≤ (k^2)^r := Nat.pow_le_pow_left (fiber_card_le _ hk _) r
    _ = _ := (pow_mul ..).symm
  calc
    _ ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ samples, M := Finset.sum_le_sum (fun T hT => hm T (Finset.mem_powersetCard.mp hT).2)
    _ = samples.card*M := by simp
    _ ≤ _ := Nat.mul_le_mul_right M hnum
theorem rich_components (A : Finset ι) (graphs : ι → Finset Pos) {n t k r b M : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (large : 4*t*r*b ≤ k) (hg : ∀ i ∈ A, graphs i ⊆ grid n)
    (hc : ∀ i ∈ A, (occupied (graphs i) k).card ≤ b*(n/k+1)) (hr : ∀ i ∈ A, n ≤ t*(graphs i).card)
    (hm : ∀ T : Finset Pos, T.card = r → (A.filter (fun i => T ⊆ graphs i)).card ≤ M) :
    A.card ≤ 8*t*k^(2+2*r)*M*n := by
  classical
  let cells := grid (n/k+1)
  have hn' : 0 < n := by omega
  have cellsub {i : ι} (hi : i ∈ A) : good (graphs i) k r ⊆ cells :=
    (Finset.filter_subset ..).trans (occupied_subset (hg i hi) k)
  have decomp {i : ι} (hi : i ∈ A) :
      cells.filter (fun c => c ∈ good (graphs i) k r) = good (graphs i) k r := by
    ext c
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => cellsub hi h))
  have hsum : ∑ i ∈ A, (good (graphs i) k r).card ≤ cells.card*(k^(2*r)*M) := calc
    _ = ∑ i ∈ A, (cells.filter (fun c => c ∈ good (graphs i) k r)).card :=
      Finset.sum_congr rfl (fun i hi => by rw [decomp hi])
    _ = ∑ c ∈ cells, (A.filter (fun i => c ∈ good (graphs i) k r)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow ..
    _ ≤ ∑ _c ∈ cells, k^(2*r)*M := Finset.sum_le_sum (fun c _ => good_per_cell A graphs hk hg hm c)
    _ = _ := by simp
  have bound : cells.card ≤ 4*n^2 := by
    have hd := Nat.div_le_self n k
    calc
      cells.card = (n/k+1)^2 := by simp [cells,grid,pow_two]
      _ ≤ (2*n)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring
  have htotal : A.card*n ≤ (8*t*k^(2+2*r)*M*n)*n := calc
    _ = ∑ _i ∈ A, n := by simp
    _ ≤ ∑ i ∈ A, (2*t*k^2)*(good (graphs i) k r).card :=
      Finset.sum_le_sum (fun i hi => good_per_graph hk hn large (hc i hi) (hr i hi))
    _ = (2*t*k^2)*∑ i ∈ A, (good (graphs i) k r).card := (Finset.mul_sum ..).symm
    _ ≤ (2*t*k^2)*(cells.card*(k^(2*r)*M)) := Nat.mul_le_mul_left _ hsum
    _ ≤ (2*t*k^2)*((4*n^2)*(k^(2*r)*M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)
    _ = _ := by rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_right htotal hn'
end Erdos101OrderedGrid
noncomputable section
namespace Erdos101Parabola
open EuclideanGeometry Erdos101OrderedGrid
open scoped Classical
def rank (X : Finset ℝ) (x : ℝ) := (X.filter (· < x)).card
def ranks (X : Finset ℝ) (p : ℝ × ℝ) : Pos := (rank X p.1,rank X p.2)
lemma rank_mono (X : Finset ℝ) : Monotone (rank X) := by
  intro x y h
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans_le h⟩
lemma rank_strict (X : Finset ℝ) {x y : ℝ} (hx : x ∈ X) (h : x < y) : rank X x < rank X y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans h⟩
  · intro he
    have hm : x ∈ X.filter (· < y) := Finset.mem_filter.mpr ⟨hx,h⟩
    rw [← he] at hm
    exact (lt_irrefl x) (Finset.mem_filter.mp hm).2
lemma rank_lt_card (X : Finset ℝ) {x : ℝ} (hx : x ∈ X) : rank X x < X.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,?_⟩
  intro he
  have hm : x ∈ X.filter (· < x) := by rw [he]; exact hx
  exact (lt_irrefl x) (Finset.mem_filter.mp hm).2
lemma ranks_inj (X : Finset ℝ) : Set.InjOn (ranks X) (↑(X ×ˢ X) : Set (ℝ × ℝ)) := by
  have inj {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) (he : rank X x = rank X y) : x = y := by
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((rank_strict X hx h).ne he)
    · exact h
    · exact False.elim ((rank_strict X hy h).ne he.symm)
  intro p hp q hq h
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨hz,hw⟩ := Finset.mem_product.mp hq
  exact Prod.ext (inj hx hz (congrArg Prod.fst h)) (inj hy hw (congrArg Prod.snd h))
def richPairs (T : Finset (EuclideanSpace ℝ (Fin 2))) (Y : (EuclideanSpace ℝ (Fin 2)) → Finset ℝ) (n t : ℕ) :=
  (T ×ˢ T).filter (fun e => e.1 ≠ e.2 ∧ n ≤ t*(Y e.1 ∩ Y e.2).card)
lemma density_bound (T : Finset (EuclideanSpace ℝ (Fin 2))) (X : Finset ℝ) (Y : (EuclideanSpace ℝ (Fin 2)) → Finset ℝ) {n s K : ℕ}
    (hn : 0 < n) (hX : X.card ≤ n) (hT : T.card ≤ n) (hY : ∀ p ∈ T, Y p ⊆ X)
    (many : n ≤ s*T.card) (rows : ∀ p ∈ T, n ≤ s*(Y p).card)
    (few : (richPairs T Y n (2*s^4)).card ≤ K*n) : n ≤ (2*s^4)*(1+K) := by
  let t := 2*s^4
  let D := T ×ˢ T
  let A := richPairs T Y n t
  let V := fun y => T.filter (fun p => y ∈ Y p)
  let O := fun e : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) => (Y e.1 ∩ Y e.2).card
  let I := ∑ y ∈ X, (V y).card
  let Z := ∑ e ∈ D, O e
  have roweq {p : (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ T) : X.filter (fun y => y ∈ Y p) = Y p := by
    ext y
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => hY p hp h))
  have inc : ∑ p ∈ T, (Y p).card = I := calc
    _ = ∑ p ∈ T, (X.filter (fun y => y ∈ Y p)).card := Finset.sum_congr rfl (fun p hp => by rw [roweq hp])
    _ = I := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p y => y ∈ Y p)
  have rn : T.card*n ≤ s*I := calc
    _ = ∑ _p ∈ T, n := by simp
    _ ≤ ∑ p ∈ T, s*(Y p).card := Finset.sum_le_sum rows
    _ = _ := by rw [← Finset.mul_sum,inc]
  have dense : n^2 ≤ s^2*I := calc
    _ ≤ (s*T.card)*n := by simpa [pow_two] using Nat.mul_le_mul_right n many
    _ = s*(T.card*n) := Nat.mul_assoc ..
    _ ≤ s*(s*I) := Nat.mul_le_mul_left s rn
    _ = _ := by ring
  have squares : ∑ y ∈ X, (V y).card^2 = Z := by
    have byY (y : ℝ) : (V y).card^2 = (D.filter (fun e => y ∈ Y e.1 ∧ y ∈ Y e.2)).card := by
      have eq : (V y ×ˢ V y) = D.filter (fun e => y ∈ Y e.1 ∧ y ∈ Y e.2) := by
        ext e
        simp only [D,V,Finset.mem_product,Finset.mem_filter]
        tauto
      rw [← eq,Finset.card_product,pow_two]
    have byE (e : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) (he : e ∈ D) :
        X.filter (fun y => y ∈ Y e.1 ∧ y ∈ Y e.2) = Y e.1 ∩ Y e.2 := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_inter]
      exact and_iff_right_of_imp (fun h => hY e.1 (Finset.mem_product.mp he).1 h.1)
    calc
      _ = ∑ y ∈ X, (D.filter (fun e => y ∈ Y e.1 ∧ y ∈ Y e.2)).card :=
        Finset.sum_congr rfl (fun y _ => byY y)
      _ = ∑ e ∈ D, (X.filter (fun y => y ∈ Y e.1 ∧ y ∈ Y e.2)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun y (e : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) => y ∈ Y e.1 ∧ y ∈ Y e.2)
      _ = _ := Finset.sum_congr rfl (fun e he => congrArg Finset.card (byE e he))
  have cs : I^2 ≤ X.card*Z := by
    have := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℕ)) (fun y => (V y).card)
    simpa [squares,I] using this
  have moment : n^3*n ≤ (s^4*Z)*n := calc
    _ = (n^2)^2 := by ring
    _ ≤ (s^2*I)^2 := Nat.pow_le_pow_left dense 2
    _ = s^4*I^2 := by ring
    _ ≤ s^4*(X.card*Z) := Nat.mul_le_mul_left _ cs
    _ ≤ s^4*(n*Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hX)
    _ = _ := by ring
  have lower : 2*n^3 ≤ t*Z := by
    change 2*n^3 ≤ (2*s^4)*Z
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right moment hn)
  have heach (e : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) (he : e ∈ D) :
      t*O e ≤ n + (if e.1 = e.2 then t*n else 0) + (if e ∈ A then t*n else 0) := by
    have bound : t*O e ≤ t*n := Nat.mul_le_mul_left _ ((Finset.card_le_card
      ((Finset.inter_subset_left).trans (hY e.1 (Finset.mem_product.mp he).1))).trans hX)
    by_cases h₁ : e.1 = e.2
    · simp [h₁]
      omega
    · by_cases h₂ : e ∈ A
      · simp [h₁,h₂]
        omega
      · have lt : ¬ n ≤ t*O e := fun hh => h₂ (Finset.mem_filter.mpr ⟨he,h₁,hh⟩)
        simp [h₁,h₂]
        omega
  have hdiag : D.filter (fun e => e.1 = e.2) = T.diag := (Finset.diag_eq_filter ..).symm
  have hA : D ∩ A = A := Finset.inter_eq_right.mpr (Finset.filter_subset ..)
  have small : D.card ≤ n^2 := by
    simpa [D,pow_two] using Nat.mul_le_mul hT hT
  have upper : t*Z ≤ n^3 + t*n^2 + K*t*n^2 := calc
    _ = ∑ e ∈ D, t*O e := Finset.mul_sum ..
    _ ≤ ∑ e ∈ D, (n + (if e.1 = e.2 then t*n else 0) + (if e ∈ A then t*n else 0)) :=
      Finset.sum_le_sum heach
    _ = D.card*n + T.card*(t*n) + A.card*(t*n) := by
      simp [Finset.sum_add_distrib,← Finset.sum_filter,hdiag,hA]
    _ ≤ n^2*n + n*(t*n) + (K*n)*(t*n) := Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_right _ hT)) (Nat.mul_le_mul_right _ few)
    _ = _ := by ring
  have finalBound : n*n^2 ≤ (t*(1+K))*n^2 := by nlinarith only [lower,upper]
  exact Nat.le_of_mul_le_mul_right finalBound (pow_pos hn _)
end Erdos101Parabola
end
noncomputable section
namespace Erdos101SecantFibers
open MvPolynomial
open scoped Classical
variable {k : Type*} [Field k]
theorem three_pencils {V P : Type*} [AddCommGroup V] [Module k V] [AddTorsor V P]
    (Q A B C : Finset P) (a b c : P) (hn : ¬ Collinear k ({a,b,c} : Set P))
    (hQ : ∀ q ∈ Q, ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C,
      q ∈ line[k,a,x] ∧ q ∈ line[k,b,y] ∧ q ∈ line[k,c,z]) :
    Q.card ≤ A.card*B.card*C.card := by
  classical
  choose x hx y hy z hz h using hQ
  let f (q : P) := if hq : q ∈ Q then ((x q hq,y q hq),z q hq) else ((a,b),c)
  have count : Q.card ≤ ((A ×ˢ B) ×ˢ C).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      change q ∈ Q at hq
      change f q ∈ (A ×ˢ B) ×ˢ C
      simp only [f,dif_pos hq,Finset.mem_product]
      exact ⟨⟨hx q hq,hy q hq⟩,hz q hq⟩
    · intro q hq r hr he
      change q ∈ Q at hq
      change r ∈ Q at hr
      obtain ⟨⟨ex,ey⟩,ez⟩ : (x q hq = x r hr ∧ y q hq = y r hr) ∧ z q hq = z r hr := by
        simpa only [f,dif_pos hq,dif_pos hr,Prod.mk.injEq] using he
      obtain ⟨qa,qb,qc⟩ := h q hq
      obtain ⟨ra,rb,rc⟩ := h r hr
      rw [← ex] at ra
      rw [← ey] at rb
      rw [← ez] at rc
      by_contra qr
      have center {u v : P} (hq' : q ∈ line[k,u,v]) (hr' : r ∈ line[k,u,v]) : u ∈ line[k,q,r] := by
        rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hq' hr' qr]
        exact left_mem_affineSpan_pair ..
      exact hn (collinear_triple_of_mem_affineSpan_pair (center qa ra) (center qb rb) (center qc rc))
  simpa using count
lemma affine_substitution_degree {σ : Type*} (F : MvPolynomial σ k) (u : σ → Polynomial k)
    (hu : ∀ i, (u i).natDegree ≤ 1) : ((eval₂Hom Polynomial.C u) F).natDegree ≤ F.totalDegree := by
  let φ := eval₂Hom Polynomial.C u
  have he : φ F = ∑ v ∈ F.support, φ (monomial v (F.coeff v)) := by
    simpa only [map_sum] using congrArg φ F.as_sum
  change (φ F).natDegree ≤ _
  rw [he]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro v hv
  change ((eval₂Hom Polynomial.C u) (monomial v (F.coeff v))).natDegree ≤ _
  rw [eval₂Hom_monomial]
  calc
    _ ≤ (Polynomial.C (F.coeff v)).natDegree + (v.prod (fun i e => (u i)^e)).natDegree :=
      Polynomial.natDegree_mul_le
    _ = (v.prod (fun i e => (u i)^e)).natDegree := by rw [Polynomial.natDegree_C,zero_add]
    _ ≤ ∑ i ∈ v.support, ((u i)^(v i)).natDegree := Polynomial.natDegree_prod_le ..
    _ ≤ ∑ i ∈ v.support, v i := Finset.sum_le_sum (fun i _ =>
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (v i) (hu i)))
    _ ≤ F.totalDegree := le_totalDegree hv
theorem line_section {σ : Type*} (F : MvPolynomial σ k) (p x : σ → k)
    (hp : eval p F ≠ 0) (Y : Finset (σ → k))
    (hY : ∀ y ∈ Y, y ∈ line[k,p,x] ∧ eval y F = 0) : Y.card ≤ F.totalDegree := by
  classical
  let u (i : σ) : Polynomial k := Polynomial.C (p i)+Polynomial.C (x i-p i)*Polynomial.X
  let g := (eval₂Hom Polynomial.C u) F
  have hv (t : k) : g.eval t = eval ((AffineMap.lineMap p x) t) F := by
    have comp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by ext; simp
    change (eval₂ Polynomial.C u F).eval t = _
    rw [polynomial_eval_eval₂,comp,eval₂_id]
    apply congrArg (fun v : σ → k => eval v F)
    funext i
    simp [u,AffineMap.lineMap_apply_module]
    ring
  have hn : g ≠ 0 := by
    intro hz
    apply hp
    simpa [hz] using (hv 0).symm
  have hsub : Y ⊆ g.roots.toFinset.image (fun t => (AffineMap.lineMap p x) t) := by
    intro y hy
    obtain ⟨hline,hzero⟩ := hY y hy
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
    exact Finset.mem_image.mpr ⟨t,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr
      (by change g.eval t = 0; rw [hv,ht,hzero])),ht⟩
  have hu (i : σ) : (u i).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans (affine_substitution_degree F u hu))))
theorem three_sample_fiber (F : MvPolynomial (Fin 2) k)
    (p x₁ x₂ x₃ z₁ z₂ z₃ : Fin 2 → k) (hp : eval p F ≠ 0)
    (hn : ¬ Collinear k ({z₁,z₂,z₃} : Set (Fin 2 → k)))
    (Q : Finset (Fin 2 → k))
    (hq : ∀ q ∈ Q, ∃ a b c : Fin 2 → k, eval a F = 0 ∧ eval b F = 0 ∧ eval c F = 0 ∧
      a ∈ line[k,p,x₁] ∧ b ∈ line[k,p,x₂] ∧ c ∈ line[k,p,x₃] ∧
      q ∈ line[k,z₁,a] ∧ q ∈ line[k,z₂,b] ∧ q ∈ line[k,z₃,c]) :
    Q.card ≤ F.totalDegree^3 := by
  classical
  choose a b c ha hb hc la lb lc qa qb qc using hq
  let A := Q.attach.image (fun q => a q.val q.property)
  let B := Q.attach.image (fun q => b q.val q.property)
  let C := Q.attach.image (fun q => c q.val q.property)
  have ha' := line_section F p x₁ hp A (by
    intro v hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨la _ q.property,ha _ q.property⟩)
  have hb' := line_section F p x₂ hp B (by
    intro v hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨lb _ q.property,hb _ q.property⟩)
  have hc' := line_section F p x₃ hp C (by
    intro v hv
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨lc _ q.property,hc _ q.property⟩)
  have hcount := three_pencils Q A B C z₁ z₂ z₃ hn (by
    intro q h
    exact ⟨_,Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_attach ..,rfl⟩,
      _,Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_attach ..,rfl⟩,
      _,Finset.mem_image.mpr ⟨⟨q,h⟩,Finset.mem_attach ..,rfl⟩,qa q h,qb q h,qc q h⟩)
  exact hcount.trans ((Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc').trans_eq (by ring))
end Erdos101SecantFibers
end
noncomputable section
namespace Erdos101SecantSamples
open EuclideanGeometry Erdos101OrderedGrid
open scoped Classical
variable {ι : Type*}
theorem repeated_sample (A : Finset ι) (graphs : ι → Finset Pos) {n t k r b : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (large : 4*t*r*b ≤ k) (space : r ≤ (grid n).card)
    (hg : ∀ i ∈ A, graphs i ⊆ grid n)
    (hc : ∀ i ∈ A, (occupied (graphs i) k).card ≤ b*(n/k+1))
    (hr : ∀ i ∈ A, n ≤ t*(graphs i).card) :
    ∃ T ⊆ grid n, T.card=r ∧ A.card ≤ 8*t*k^(2+2*r)*(A.filter (fun i => T ⊆ graphs i)).card*n := by
  classical
  let m (T : Finset Pos) := (A.filter (fun i => T ⊆ graphs i)).card
  obtain ⟨T₀,hs₀,hn₀⟩ := Finset.exists_subset_card_eq space
  obtain ⟨T,hT,hmax⟩ := ((grid n).powersetCard r).exists_max_image m
    ⟨T₀,Finset.mem_powersetCard.mpr ⟨hs₀,hn₀⟩⟩
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hT
  refine ⟨T,hsub,hcard,rich_components A graphs hk hn large hg hc hr ?_⟩
  intro B hB
  by_cases h : B ⊆ grid n
  · exact hmax B (Finset.mem_powersetCard.mpr ⟨h,hB⟩)
  · have he : A.filter (fun i => B ⊆ graphs i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i hi hs => h (hs.trans (hg i hi)))
    simp [he]
lemma line_card (S : Finset (EuclideanSpace ℝ (Fin 2))) (hcap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) (a b : (EuclideanSpace ℝ (Fin 2))) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set (EuclideanSpace ℝ (Fin 2))) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩
lemma avoid_pairs (E : Finset ι) (S : Finset (EuclideanSpace ℝ (Fin 2))) (left right : ι → (EuclideanSpace ℝ (Fin 2)))
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (P : Finset (ι × ι)) (hN : 8*P.card < E.card) :
    ∃ c ∈ E, ∀ z ∈ P, left c ∉ line[ℝ,left z.1,left z.2] ∧ right c ∉ line[ℝ,right z.1,right z.2] := by
  classical
  let hit (f : ι → (EuclideanSpace ℝ (Fin 2))) (z : ι × ι) := E.filter (fun i => f i ∈ line[ℝ,f z.1,f z.2])
  have hcount (f : ι → (EuclideanSpace ℝ (Fin 2))) (hinj : Set.InjOn f E) (hf : ∀ i ∈ E, f i ∈ S) (z) :
      (hit f z).card ≤ 4 := by
    apply le_trans _ (line_card S hcap (f z.1) (f z.2))
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_filter.mpr ⟨hf i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
    · exact hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset ..))
  let B := P.biUnion (fun z => hit left z ∪ hit right z)
  have hB : B.card ≤ 8*P.card := calc
    _ ≤ ∑ z ∈ P, (hit left z ∪ hit right z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ P, 8 := Finset.sum_le_sum (fun z _ => (Finset.card_union_le ..).trans
      (Nat.add_le_add (hcount left hl (fun i hi => (hs i hi).1) z)
        (hcount right hr (fun i hi => (hs i hi).2) z)))
    _ = _ := by simp [mul_comm]
  obtain ⟨c,hc⟩ := Finset.sdiff_nonempty_of_card_lt_card (hB.trans_lt hN)
  obtain ⟨hcE,hout⟩ := Finset.mem_sdiff.mp hc
  refine ⟨c,hcE,fun z hz => ⟨fun h => hout ?_,fun h => hout ?_⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcE,h⟩)⟩
  · exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcE,h⟩)⟩
def independentTriple (left right : ι → (EuclideanSpace ℝ (Fin 2))) (a b c : ι) : Prop :=
  (¬ Collinear ℝ ({left a,left b,left c} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
  (¬ Collinear ℝ ({right a,right b,right c} : Set (EuclideanSpace ℝ (Fin 2))))
def frame (left right : ι → (EuclideanSpace ℝ (Fin 2))) (a b c d : ι) : Prop :=
  independentTriple left right a b c ∧ independentTriple left right a b d ∧
  independentTriple left right a c d ∧ independentTriple left right b c d
theorem frame_with_first (E : Finset ι) (S : Finset (EuclideanSpace ℝ (Fin 2))) (left right : ι → (EuclideanSpace ℝ (Fin 2)))
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (hN : 25 ≤ E.card) {a : ι} (ha : a ∈ E) :
    ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E, frame left right a b c d := by
  classical
  have noncol {p q r : (EuclideanSpace ℝ (Fin 2))} (hpq : p ≠ q) (hn : r ∉ line[ℝ,p,q]) :
      ¬ Collinear ℝ ({p,q,r} : Set (EuclideanSpace ℝ (Fin 2))) := fun h =>
    hn (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)
  have make {i j v} (hi : i ∈ E) (hj : j ∈ E) (hne : i ≠ j)
      (h : left v ∉ line[ℝ,left i,left j] ∧ right v ∉ line[ℝ,right i,right j]) :
      independentTriple left right i j v :=
    ⟨noncol (fun e => hne (hl hi hj e)) h.1,noncol (fun e => hne (hr hi hj e)) h.2⟩
  obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne (s := E) (show 1 < E.card by omega) a
  have hab := Ne.symm hba
  obtain ⟨c,hc,off⟩ := avoid_pairs E S left right hs hcap hl hr {(a,b)} (by simp; omega)
  have abc := make ha hb hab (off (a,b) (by simp))
  have hac : a ≠ c := fun e => ne₁₃_of_not_collinear abc.1 (congrArg left e)
  have hbc : b ≠ c := fun e => ne₂₃_of_not_collinear abc.1 (congrArg left e)
  let P : Finset (ι × ι) := {(a,b),(a,c),(b,c)}
  have hP : P.card ≤ 3 := Finset.card_le_three
  obtain ⟨d,hd,off'⟩ := avoid_pairs E S left right hs hcap hl hr P (by omega)
  exact ⟨b,hb,c,hc,d,hd,abc,make ha hb hab (off' (a,b) (by simp [P])),
    make ha hc hac (off' (a,c) (by simp [P])),make hb hc hbc (off' (b,c) (by simp [P]))⟩
theorem simultaneous_frames (E : Finset ι) (S : Finset (EuclideanSpace ℝ (Fin 2))) (left right : ι → (EuclideanSpace ℝ (Fin 2)))
    (hs : ∀ i ∈ E, left i ∈ S ∧ right i ∈ S) (hcap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hl : Set.InjOn left E) (hr : Set.InjOn right E) (hN : 25 ≤ E.card) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E,
      independentTriple left right a b c ∧ independentTriple left right a b d ∧
      independentTriple left right a c d ∧ independentTriple left right b c d := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  exact ⟨a,ha,frame_with_first E S left right hs hcap hl hr hN ha⟩
abbrev Poly := MvPolynomial (Fin 2) ℝ
def hasPivot (F : Poly) (p q x z : (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ y : (EuclideanSpace ℝ (Fin 2)), MvPolynomial.eval (fun i => y i) F=0 ∧ y ∈ line[ℝ,p,x] ∧ q ∈ line[ℝ,z,y]
def coord := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
lemma coord_line {p x y : (EuclideanSpace ℝ (Fin 2))} (h : y ∈ line[ℝ,p,x]) :
    coord y ∈ line[ℝ,coord p,coord x] := by
  obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨s,?_⟩
  rw [← hs]
  simp [AffineMap.lineMap_apply_module]
lemma coord_noncol {x y z : (EuclideanSpace ℝ (Fin 2))} (h : ¬ Collinear ℝ ({x,y,z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬ Collinear ℝ ({coord x,coord y,coord z} : Set (Fin 2 → ℝ)) := by
  intro h'
  obtain ⟨b,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h'
  apply h ((collinear_iff_exists_forall_eq_smul_vadd _).mpr ?_)
  refine ⟨coord.symm b,coord.symm v,?_⟩
  intro a ha
  have hm : coord a ∈ ({coord x,coord y,coord z} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl <;> simp
  obtain ⟨s,hs⟩ := hv _ hm
  refine ⟨s,?_⟩
  apply coord.injective
  simpa [vadd_eq_add] using hs
theorem sample_first_centers (F : Poly) (A : Finset ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))) (left right : ι → (EuclideanSpace ℝ (Fin 2)))
    (a b c : ι) (hn : ¬ Collinear ℝ ({right a,right b,right c} : Set (EuclideanSpace ℝ (Fin 2))))
    (outside : ∀ e ∈ A, MvPolynomial.eval (fun i => e.1 i) F ≠ 0)
    (hits : ∀ e ∈ A, hasPivot F e.1 e.2 (left a) (right a) ∧
      hasPivot F e.1 e.2 (left b) (right b) ∧ hasPivot F e.1 e.2 (left c) (right c)) :
    A.card ≤ F.totalDegree^3*(A.image Prod.fst).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  let fiber := A.filter (fun w => w.1=e.1)
  let endpoint (w : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) := coord w.2
  have hinj : Set.InjOn endpoint fiber := by
    intro w hw s hs h
    exact Prod.ext ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hs).2.symm)
      (coord.injective h)
  change fiber.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  apply Erdos101SecantFibers.three_sample_fiber F (coord e.1) (coord (left a)) (coord (left b))
    (coord (left c)) (coord (right a)) (coord (right b)) (coord (right c)) (outside e he) (coord_noncol hn)
  intro q hq
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hwA,hp'⟩ := Finset.mem_filter.mp hw
  obtain ⟨⟨y,hy,ly,ry⟩,⟨u,hu,lu,ru⟩,⟨v,hv,lv,rv⟩⟩ := hits w hwA
  rw [hp'] at ly lu lv
  exact ⟨coord y,coord u,coord v,hy,hu,hv,coord_line ly,coord_line lu,coord_line lv,
    coord_line ry,coord_line ru,coord_line rv⟩
end Erdos101SecantSamples
end
noncomputable section
namespace Erdos101SecantOrder
open Polynomial Set
open scoped Classical
def diff : ℕ → ℝ[X] → ℝ[X]
  | 0, f => f
  | i+1, f => diff i f.derivative
def code (d : ℕ) (f : ℝ[X]) (x : ℝ) (i : Fin (d+1)) : SignType :=
  SignType.sign ((diff i.val f).eval x)
lemma head {d : ℕ} {f g : ℝ[X]} {x y : ℝ} (h : code d f x = code d g y) :
    SignType.sign (f.eval x) = SignType.sign (g.eval y) := congrFun h 0
lemma tail {d : ℕ} {f g : ℝ[X]} {x y : ℝ} (h : code (d+1) f x = code (d+1) g y) :
    code d f.derivative x = code d g.derivative y := funext (fun i => congrFun h i.succ)
lemma combine {d : ℕ} {f g : ℝ[X]} {x y : ℝ}
    (h : SignType.sign (f.eval x) = SignType.sign (g.eval y))
    (t : code d f.derivative x = code d g.derivative y) : code (d+1) f x = code (d+1) g y := by
  funext i; refine Fin.cases h (fun j => congrFun t j) i
lemma derivative_degree {f : ℝ[X]} {d : ℕ} (h : f.natDegree ≤ d+1) : f.derivative.natDegree ≤ d :=
  (Polynomial.natDegree_derivative_le _).trans (by omega)
lemma constant_code {f : ℝ[X]} (deg : f.natDegree ≤ 0) (a b : ℝ) : code 0 f a = code 0 f b := by
  funext i; fin_cases i; change SignType.sign (f.eval a) = SignType.sign (f.eval b)
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)]; simp
lemma sign_nonneg {x y : ℝ} (same : SignType.sign x = SignType.sign y) (hy : 0 ≤ y) : 0 ≤ x := by
  by_contra! hx
  exact (not_lt_of_ge hy) (sign_eq_neg_one_iff.mp (same.symm.trans (sign_neg hx)))
lemma sign_nonpos {x y : ℝ} (same : SignType.sign x = SignType.sign y) (hy : y ≤ 0) : x ≤ 0 := by
  by_contra! hx
  exact (not_lt_of_ge hy) (sign_eq_one_iff.mp (same.symm.trans (sign_pos hx)))
lemma directions {f : ℝ[X]} {a b : ℝ}
    (constant : ∀ z ∈ Icc a b, SignType.sign (f.derivative.eval z) = SignType.sign (f.derivative.eval a)) :
    (0 ≤ f.derivative.eval a → MonotoneOn f.eval (Icc a b)) ∧
    (f.derivative.eval a ≤ 0 → AntitoneOn f.eval (Icc a b)) := by
  constructor <;> intro h
  · apply monotoneOn_of_deriv_nonneg (convex_Icc ..) f.continuous.continuousOn f.differentiable.differentiableOn
    intro x hx; rw [f.deriv]; exact sign_nonneg (constant _ (interior_subset hx)) h
  · apply antitoneOn_of_deriv_nonpos (convex_Icc ..) f.continuous.continuousOn f.differentiable.differentiableOn
    intro x hx; rw [f.deriv]; exact sign_nonpos (constant _ (interior_subset hx)) h
theorem interval_code (d : ℕ) {f : ℝ[X]} (deg : f.natDegree ≤ d) {a b : ℝ}
    (same : code d f a = code d f b) {z : ℝ} (hz : z ∈ Icc a b) : code d f a = code d f z := by
  induction d generalizing f a b z with
  | zero => exact constant_code deg a z
  | succ d ih =>
    have t := tail same
    have within (x : ℝ) (hx : x ∈ Icc a b) := ih (derivative_degree deg) t hx
    apply combine _ (within z hz)
    have dir := directions (fun x hx => (head (within x hx)).symm)
    have ab := hz.1.trans hz.2
    obtain pos | neg := le_total 0 (f.derivative.eval a)
    · have mono := dir.1 pos
      have left := SignType.sign.monotone (mono (left_mem_Icc.mpr ab) hz hz.1)
      have right := SignType.sign.monotone (mono hz (right_mem_Icc.mpr ab) hz.2)
      exact le_antisymm left (right.trans (head same).symm.le)
    · have anti := dir.2 neg
      have left := SignType.sign.monotone (anti (left_mem_Icc.mpr ab) hz hz.1)
      have right := SignType.sign.monotone (anti hz (right_mem_Icc.mpr ab) hz.2)
      exact le_antisymm ((head same).le.trans right) left
theorem reverse_codes (d : ℕ) {f g : ℝ[X]} (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    {a b c e : ℝ} (ab : a ≤ b) (ec : e ≤ c) (ac : code d f a = code d g c)
    (be : code d f b = code d g e) : code d f a = code d f b := by
  induction d generalizing f g with
  | zero => exact constant_code df a b
  | succ d ih =>
    have df' := derivative_degree df
    have dg' := derivative_degree dg
    have t := ih df' dg' (tail ac) (tail be)
    have tg := (tail be).symm.trans (t.symm.trans (tail ac))
    have fdir := directions (fun x hx => (head (interval_code d df' t hx)).symm)
    have gdir := directions (fun x hx => (head (interval_code d dg' tg hx)).symm)
    have sg := head ((tail be).symm.trans t.symm)
    apply combine _ t
    obtain pos | neg := le_total 0 (f.derivative.eval a)
    · have h := SignType.sign.monotone (fdir.1 pos (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)
      have k := SignType.sign.monotone (gdir.1 (sign_nonneg sg pos) (left_mem_Icc.mpr ec) (right_mem_Icc.mpr ec) ec)
      exact le_antisymm h ((head be).le.trans (k.trans (head ac).symm.le))
    · have h := SignType.sign.monotone (fdir.2 neg (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)
      have k := SignType.sign.monotone (gdir.2 (sign_nonpos sg neg) (left_mem_Icc.mpr ec) (right_mem_Icc.mpr ec) ec)
      exact le_antisymm ((head ac).le.trans (k.trans (head be).symm.le)) h
lemma different_from_root {d : ℕ} {f : ℝ[X]} (df : f.natDegree ≤ d) (nonzero : f ≠ 0)
    {a b : ℝ} (ab : a < b) (ra : f.eval a = 0) : code d f a ≠ code d f b := by
  intro same
  apply nonzero
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.Icc_infinite ab).mono
  intro z hz
  have eq := head (interval_code d df same hz)
  exact sign_eq_zero_iff.mp (eq.symm.trans (ra ▸ sign_zero))
theorem cut_iff {d : ℕ} {f g : ℝ[X]} (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    (nf : f ≠ 0) (ng : g ≠ 0) {u v t : ℝ} (fu : f.eval u = 0) (gv : g.eval v = 0)
    (roots : code d f u = code d g v) (cuts : code d f t = code d g t) : u < t ↔ v < t := by
  constructor
  · intro h; by_contra! bad
    exact different_from_root df nf h fu (reverse_codes d df dg h.le bad roots cuts)
  · intro h; by_contra! bad
    exact different_from_root dg ng h gv (reverse_codes d dg df h.le bad roots.symm cuts.symm)
end Erdos101SecantOrder
end
noncomputable section
namespace Erdos101SecantCuts
open Polynomial Set Erdos101SecantOrder
open scoped Classical
def SameSide (a b t : ℝ) : Prop := (a<t ↔ b<t) ∧ (a=t ↔ b=t)
def SameCell (B : Finset ℝ) (a b : ℝ) : Prop := ∀ t ∈ B, SameSide a b t
lemma sameCell_symm {B : Finset ℝ} {a b : ℝ} (same : SameCell B a b) : SameCell B b a :=
  fun t ht => ⟨(same t ht).1.symm,(same t ht).2.symm⟩
lemma no_cut {B : Finset ℝ} {a b : ℝ} (ab : a<b) (same : SameCell B a b)
    {t : ℝ} (ht : t ∈ B) : t ∉ Icc a b := by
  intro mem
  rcases mem.1.eq_or_lt with eq | lt
  · exact ab.ne (eq.trans (((same t ht).2.mp eq).symm))
  · exact (not_lt_of_ge mem.2) ((same t ht).1.mp lt)
lemma constant_sign_forward (f : ℝ[X]) {a b : ℝ} (ab : a<b)
    (same : SameCell f.roots.toFinset a b) : SignType.sign (f.eval a) = SignType.sign (f.eval b) := by
  by_cases hz : f=0
  · simp [hz]
  have away (z : ℝ) (mem : z ∈ Icc a b) (zero : f.eval z=0) : False :=
    no_cut ab same (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr zero)) mem
  rcases lt_or_gt_of_ne (away a (left_mem_Icc.mpr ab.le)) with neg|pos
  · have last : f.eval b < 0 := by
      by_contra! bad
      obtain ⟨z,mem,hz⟩ := intermediate_value_Icc ab.le f.continuous.continuousOn (show (0:ℝ) ∈ Icc (f.eval a) (f.eval b) from ⟨neg.le,bad⟩)
      exact away z mem hz
    rw [sign_neg neg, sign_neg last]
  · have last : 0 < f.eval b := by
      by_contra! bad
      obtain ⟨z,mem,hz⟩ := intermediate_value_Icc' ab.le f.continuous.continuousOn (show (0:ℝ) ∈ Icc (f.eval b) (f.eval a) from ⟨bad,pos.le⟩)
      exact away z mem hz
    rw [sign_pos pos,sign_pos last]
lemma constant_sign (f : ℝ[X]) {a b : ℝ} (same : SameCell f.roots.toFinset a b) :
    SignType.sign (f.eval a) = SignType.sign (f.eval b) := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact constant_sign_forward f lt same
  · rw [eq]
  · exact (constant_sign_forward f gt (sameCell_symm same)).symm
lemma root_unique {d : ℕ} {f : ℝ[X]} (deg : f.natDegree ≤ d) (nonzero : f ≠ 0)
    {u t : ℝ} (root : f.eval u=0) (same : code d f u=code d f t) : u=t := by
  have sub (a b : ℝ) (lt : a<b) (ra : f.eval a=0) (eq : code d f a=code d f b) : False := by
    apply nonzero (f.eq_zero_of_infinite_isRoot ((Set.Icc_infinite lt).mono ?_))
    intro z hz
    have h := congrFun (interval_code d deg eq hz) 0
    change SignType.sign (f.eval a) = SignType.sign (f.eval z) at h
    exact sign_eq_zero_iff.mp (h.symm.trans (ra ▸ sign_zero))
  rcases lt_trichotomy u t with h|h|h
  · exact False.elim (sub u t h root same)
  · exact h
  · have hh := congrFun same 0
    change SignType.sign (f.eval u) = SignType.sign (f.eval t) at hh
    exact False.elim (sub t u h (sign_eq_zero_iff.mp (hh.symm.trans (root ▸ sign_zero))) same.symm)
lemma root_position {d : ℕ} {f g : ℝ[X]} (df : f.natDegree ≤ d) (dg : g.natDegree ≤ d)
    (nf : f ≠ 0) (ng : g ≠ 0) {u v t : ℝ} (fu : f.eval u=0) (gv : g.eval v=0)
    (rs : code d f u=code d g v) (cs : code d f t=code d g t) : SameSide u v t := by
  refine ⟨cut_iff df dg nf ng fu gv rs cs,?_⟩
  constructor
  · rintro rfl; exact root_unique dg ng gv (rs.symm.trans cs)
  · rintro rfl; exact root_unique df nf fu (rs.trans cs.symm)
def Pulls (R : ℝ → ℝ → Prop) (K : ℕ) : Prop :=
  ∀ t : ℝ, ∃ B : Finset ℝ, B.card ≤ K ∧ ∀ {x x' y y' : ℝ}, R x y → R x' y' →
    SameCell B x x' → SameSide y y' t
def Branch (f : ℝ → ℝ[X]) (d : ℕ) (σ : Fin (d+1) → SignType) (x y : ℝ) : Prop :=
  f x ≠ 0 ∧ (f x).eval y=0 ∧ code d (f x) y=σ
theorem branch_pulls (f : ℝ → ℝ[X]) (d e : ℕ) (degree : ∀ x, (f x).natDegree ≤ d)
    (profiles : ∀ t : ℝ, ∀ i : Fin (d+1), ∃ P : ℝ[X], P.natDegree ≤ e ∧
      ∀ x : ℝ, (diff i.val (f x)).eval t = P.eval x) (σ : Fin (d+1) → SignType) :
    Pulls (Branch f d σ) ((d+1)*e) := by
  classical
  intro t
  choose P deg val using profiles t
  let B := Finset.univ.biUnion (fun i => (P i).roots.toFinset)
  have bound : B.card ≤ (d+1)*e := calc
    _ ≤ ∑ i : Fin (d+1), (P i).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (d+1), e := Finset.sum_le_sum (fun i _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (deg i)))
    _ = _ := by simp
  refine ⟨B,bound,?_⟩
  intro x x' y y' h h' same
  refine root_position (degree x) (degree x') h.1 h'.1 h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm) ?_
  funext i
  simp only [Erdos101SecantOrder.code,val]
  apply constant_sign
  exact fun u hu => same u (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩)
theorem compose {R T : ℝ → ℝ → Prop} {k l : ℕ} (first : Pulls R k) (second : Pulls T l) :
    Pulls (fun x z => ∃ y, R x y ∧ T y z) (l*k) := by
  classical
  intro t
  obtain ⟨C,size,after⟩ := second t
  choose B bd before using first
  refine ⟨C.biUnion B,?_,?_⟩
  · calc
      _ ≤ ∑ v ∈ C, (B v).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ C, k := Finset.sum_le_sum (fun v _ => bd v)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right k size
  · intro x x' z z' h h' same
    obtain ⟨y,xy,yz⟩ := h
    obtain ⟨y',xy',yz'⟩ := h'
    apply after yz yz'
    intro c hc
    apply before c xy xy'
    exact fun b hb => same b (Finset.mem_biUnion.mpr ⟨c,hc,hb⟩)
end Erdos101SecantCuts
end
noncomputable section
namespace Erdos101SecantBlocks
open Erdos101SecantCuts Erdos101Parabola Erdos101OrderedGrid
open scoped Classical
def key (B : Finset ℝ) (x : ℝ) := (rank B x,decide (x ∈ B))
lemma key_controls {B : Finset ℝ} {a b : ℝ} (eq : key B a=key B b) : SameCell B a b := by
  have r : rank B a = rank B b := congrArg Prod.fst eq
  have e : (a ∈ B) ↔ b ∈ B := by simpa only [key,decide_eq_decide] using congrArg Prod.snd eq
  have eqIf {x y : ℝ} (rk : rank B x=rank B y) (hx : x∈B) (hy : y∈B) : x=y := by
    rcases lt_trichotomy x y with lt|h|gt
    · exact False.elim ((rank_strict B hx lt).ne rk)
    · exact h
    · exact False.elim ((rank_strict B hy gt).ne rk.symm)
  intro z hz
  have threshold {x y : ℝ} (rk : rank B x=rank B y) (mem : x∈B ↔ y∈B) (h : x<z) : y<z := by
    by_contra! bad
    rcases bad.eq_or_lt with gz|lt
    · exact h.ne ((eqIf rk (mem.mpr (gz ▸ hz)) (gz ▸ hz)).trans gz.symm)
    · exact ((rank_mono B h.le).trans_lt (rank_strict B hz lt)).ne rk
  refine ⟨⟨threshold r e,threshold r.symm e.symm⟩,?_⟩
  constructor
  · rintro rfl; exact (eqIf r hz (e.mp hz)).symm
  · rintro rfl; exact eqIf r (e.mpr hz) hz
lemma bucket_cuts (X : Finset ℝ) (g : ℝ → ℕ) (m : ℕ) (mono : Monotone g)
    (bounded : ∀ x∈X, g x < m) : ∃ V : Finset ℝ, V.card ≤ m ∧
      ∀ x ∈ X, ∀ y ∈ X, SameCell V x y → g x = g y := by
  classical
  let J := X.image g
  let fiber (j : J) := X.filter (fun x => g x=j.val)
  have active (j : J) : (fiber j).Nonempty := by
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp j.property
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,e⟩⟩
  let start (j : J) := (fiber j).min' (active j)
  let V := J.attach.image start
  have bound : J ⊆ Finset.range m := by
    intro v hv; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (bounded x hx)
  have small : V.card ≤ m := calc
    _ ≤ J.attach.card := Finset.card_image_le
    _ = J.card := Finset.card_attach
    _ ≤ (Finset.range m).card := Finset.card_le_card bound
    _ = _ := Finset.card_range _
  refine ⟨V,small,?_⟩
  intro x hx y hy cells
  have forbid {a b : ℝ} (hb : b ∈ X) (cuts : ∀ z ∈ V, a<z ↔ b<z) (lt : g a<g b) : False := by
    let j : J := ⟨g b,Finset.mem_image_of_mem g hb⟩
    have hm : start j ∈ fiber j := Finset.min'_mem _ _
    have value : g (start j)=g b := (Finset.mem_filter.mp hm).2
    have top : start j ≤ b := Finset.min'_le (fiber j) b (show b ∈ fiber j from Finset.mem_filter.mpr ⟨hb,rfl⟩)
    have bottom : a<start j := by
      by_contra! other; exact (not_lt_of_ge (value ▸ mono other)) lt
    have included : start j ∈ V := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
    exact (not_lt_of_ge top) ((cuts _ included).mp bottom)
  exact le_antisymm (le_of_not_gt (forbid hx (fun z h => (cells z h).1.symm)))
    (le_of_not_gt (forbid hy (fun z h => (cells z h).1)))
theorem occupied_le {R : ℝ → ℝ → Prop} {K : ℕ} (pull : Pulls R K) (X : Finset ℝ)
    (P : Finset (ℝ × ℝ)) (inside : P ⊆ X ×ˢ X) (hits : ∀ p∈P, R p.1 p.2) (k : ℕ) :
    (occupied (P.image (ranks X)) k).card ≤ 2*(K+2)*(X.card/k+1) := by
  classical
  let m := X.card/k+1
  let g (a : ℝ) := rank X a/k
  have mono : Monotone g := fun _ _ h => Nat.div_le_div_right (rank_mono X h)
  have bounded (x : ℝ) (hx : x∈X) : g x < m := Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt_card X hx).le)
  obtain ⟨V,small,controls⟩ := bucket_cuts X g m mono bounded
  choose B size pulls using pull
  let C := V ∪ V.biUnion B
  have cb : C.card ≤ m + m*K := calc
    _ ≤ V.card+(V.biUnion B).card := Finset.card_union_le ..
    _ ≤ V.card+∑ t ∈ V, (B t).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ V.card+∑ _ ∈ V, K := Nat.add_le_add_left (Finset.sum_le_sum (fun t _ => size t)) _
    _ ≤ _ := by simpa using Nat.add_le_add small (Nat.mul_le_mul_right K small)
  let cells := occupied (P.image (ranks X)) k
  have found (b : cells) : ∃ p ∈ P, block k (ranks X p) = b.val := by
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp b.property
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨p,hp,eq⟩
  choose pt mem blockEq using found
  let index (j : cells) := key C (pt j).1
  have inj : Function.Injective index := by
    intro i j eq
    have h := key_controls eq
    have si := Finset.mem_product.mp (inside (mem i))
    have sj := Finset.mem_product.mp (inside (mem j))
    have inX : SameCell V (pt i).1 (pt j).1 := fun t ht => h t (Finset.mem_union_left _ ht)
    have inY : SameCell V (pt i).2 (pt j).2 := by
      intro t ht
      apply pulls t (hits _ (mem i)) (hits _ (mem j))
      exact fun z hz => h z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,ht,hz⟩))
    apply Subtype.ext
    rw [← blockEq i,← blockEq j]
    exact Prod.ext (controls _ si.1 _ sj.1 inX) (controls _ si.2 _ sj.2 inY)
  have bounds : cells.attach.image index ⊆ Finset.range (C.card+1) ×ˢ (Finset.univ : Finset Bool) := by
    intro q hq; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le ..)),Finset.mem_univ _⟩
  have cm := Finset.card_le_card bounds
  rw [Finset.card_image_of_injective _ inj,Finset.card_attach,Finset.card_product,Finset.card_range] at cm
  change cells.card ≤ 2*(K+2)*m
  have mpos : 1 ≤ m := Nat.le_add_left 1 _
  simp only [Finset.card_univ,Fintype.card_bool] at cm
  nlinarith only [cm,cb,mpos]
theorem colored_occupied {ι : Type*} [Fintype ι] (R : ι → ℝ → ℝ → Prop) {K : ℕ}
    (pull : ∀ i, Pulls (R i) K) (X : Finset ℝ) (P : Finset (ℝ × ℝ))
    (inside : P ⊆ X ×ˢ X) (hits : ∀ p∈P, ∃ i, R i p.1 p.2) (k : ℕ) :
    (occupied (P.image (ranks X)) k).card ≤ (Fintype.card ι*(2*(K+2)))*(X.card/k+1) := by
  classical
  let part (i : ι) := P.filter (fun p => R i p.1 p.2)
  let boxes (i : ι) := occupied ((part i).image (ranks X)) k
  have cover : occupied (P.image (ranks X)) k ⊆ Finset.univ.biUnion boxes := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨i,hi⟩ := hits p hp
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hi⟩ : p ∈ part i))⟩
  have bound (i : ι) : (boxes i).card ≤ 2*(K+2)*(X.card/k+1) :=
    occupied_le (pull i) X (part i) ((Finset.filter_subset ..).trans inside) (fun _ hp => (Finset.mem_filter.mp hp).2) k
  calc
    _ ≤ (Finset.univ.biUnion boxes).card := Finset.card_le_card cover
    _ ≤ ∑ i : ι, (boxes i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ι, 2*(K+2)*(X.card/k+1) := Finset.sum_le_sum (fun i _ => bound i)
    _ = _ := by simp [Nat.mul_assoc]
end Erdos101SecantBlocks
end
noncomputable section
namespace Erdos101SecantPolynomials
open Polynomial Erdos101SecantOrder Erdos101SecantCuts
open scoped Classical
abbrev Bi := Polynomial (Polynomial ℝ)
def specialize (P : Bi) (x : ℝ) : ℝ[X] := P.map (evalRingHom x)
def evalAt (x y : ℝ) : Bi →+* ℝ := (evalRingHom y).comp (mapRingHom (evalRingHom x))
def scalar (a : ℝ) : Bi := C (C a)
def input : Bi := C X
def output : Bi := X
@[simp] lemma eval_scalar (x y a : ℝ) : evalAt x y (scalar a)=a := by simp [evalAt,scalar]
@[simp] lemma eval_input (x y : ℝ) : evalAt x y input=x := by simp [evalAt,input]
@[simp] lemma eval_output (x y : ℝ) : evalAt x y output=y := by simp [evalAt,output]
def Box (d : ℕ) (P : Bi) : Prop := P.natDegree ≤ d ∧ ∀ i, (P.coeff i).natDegree ≤ d
lemma Box.mono {P : Bi} {d e : ℕ} (Pbd : Box d P) (de : d ≤ e) : Box e P :=
  ⟨Pbd.1.trans de,fun i => (Pbd.2 i).trans de⟩
lemma box_scalar (a : ℝ) : Box 0 (scalar a) := by
  refine ⟨by simp [scalar],?_⟩
  intro i; rw [scalar,coeff_C]; split <;> simp
lemma box_input : Box 1 input := by
  refine ⟨by simp [input],?_⟩
  intro i; rw [input,coeff_C]; split <;> simp
lemma box_output : Box 1 output := by
  refine ⟨by simp [output],?_⟩
  intro i; rw [output,coeff_X]; split <;> simp
lemma Box.add {P Q : Bi} {d : ℕ} (h : Box d P) (k : Box d Q) : Box d (P+Q) := by
  refine ⟨(natDegree_add_le ..).trans (max_le h.1 k.1),?_⟩
  intro i; rw [coeff_add]; exact (natDegree_add_le ..).trans (max_le (h.2 i) (k.2 i))
lemma Box.sub {P Q : Bi} {d : ℕ} (h : Box d P) (k : Box d Q) : Box d (P-Q) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le h.1 k.1),?_⟩
  intro i; rw [coeff_sub]; exact (natDegree_sub_le ..).trans (max_le (h.2 i) (k.2 i))
lemma Box.mul {P Q : Bi} {d e : ℕ} (h : Box d P) (k : Box e Q) : Box (d+e) (P*Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 k.1),?_⟩
  intro i; rw [coeff_mul]; apply Polynomial.natDegree_sum_le_of_forall_le
  intro u _; exact natDegree_mul_le.trans (Nat.add_le_add (h.2 u.1) (k.2 u.2))
lemma Box.pow {P : Bi} {d : ℕ} (h : Box d P) (n : ℕ) : Box (d*n) (P^n) := by
  induction n with
  | zero => simpa [scalar] using box_scalar 1
  | succ n ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h
lemma box_sum {α : Type*} (A : Finset α) {P : α → Bi} {d : ℕ} (bd : ∀ a∈A, Box d (P a)) :
    Box d (∑ a∈A, P a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa [scalar] using (box_scalar 0).mono (Nat.zero_le d)
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (bd a (Finset.mem_insert_self ..)).add (ih (fun j hj => bd j (Finset.mem_insert_of_mem hj)))
def outerDiff : ℕ → Bi → Bi
  | 0, P => P
  | i+1, P => outerDiff i P.derivative
lemma diff_specialize (i : ℕ) (P : Bi) (x : ℝ) : diff i (specialize P x) = specialize (outerDiff i P) x := by
  induction i generalizing P with
  | zero => rfl
  | succ i ih => simpa only [diff,outerDiff,specialize,derivative_map] using ih P.derivative
lemma diff_bound (i : ℕ) (P : Bi) {d : ℕ} (bd : ∀ n, (P.coeff n).natDegree ≤ d) :
    ∀ n, ((outerDiff i P).coeff n).natDegree ≤ d := by
  induction i generalizing P with
  | zero => exact bd
  | succ i ih =>
    apply ih P.derivative
    intro n; rw [coeff_derivative]
    have e : (n : ℝ[X])+1=C ((n : ℝ)+1) := by simp
    rw [e]; exact (natDegree_mul_C_le ..).trans (bd _)
lemma horizontal (P : Bi) {d : ℕ} (bd : ∀ n, (P.coeff n).natDegree ≤ d) (t : ℝ) :
    (P.eval (C t)).natDegree ≤ d := by
  rw [eval_eq_sum_range]; apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _; rw [← map_pow]; exact (natDegree_mul_C_le ..).trans (bd i)
theorem polynomial_pulls (P : Bi) {d : ℕ} (bound : Box d P) (σ : Fin (d+1) → SignType) :
    Pulls (Branch (specialize P) d σ) ((d+1)*d) := by
  apply branch_pulls
  · intro x; exact natDegree_map_le.trans bound.1
  · intro t i
    let Q := outerDiff i.val P
    refine ⟨Q.eval (C t),horizontal Q (diff_bound i.val _ bound.2) t,?_⟩
    intro x; rw [diff_specialize]
    have h := Polynomial.eval_map_apply (p := Q) (f := evalRingHom x) (C t)
    simpa [Q,specialize] using h
end Erdos101SecantPolynomials
end
noncomputable section
namespace Erdos101SecantCoordinates
open Erdos101SecantPolynomials Polynomial
open scoped Classical
abbrev Point := ℝ × ℝ
abbrev PlanePoly := MvPolynomial (Fin 2) ℝ
def value (F : PlanePoly) (p : Point) := MvPolynomial.eval ![p.1,p.2] F
def subst (F : PlanePoly) (d : ℕ) (A B D : Bi) : Bi :=
  ∑ m ∈ F.support, scalar (F.coeff m)*A^(m 0)*B^(m 1)*D^(d-(m 0+m 1))
lemma exponent_bound {F : PlanePoly} {d : ℕ} (deg : F.totalDegree ≤ d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 ≤ d := by
  have h := (MvPolynomial.le_totalDegree hm).trans deg
  have exp : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  exact exp ▸ h
lemma expansion (F : PlanePoly) (p : Point) :
    value F p = ∑ m ∈ F.support, F.coeff m*p.1^(m 0)*p.2^(m 1) := by
  change MvPolynomial.eval ![p.1,p.2] F = _
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp [mul_assoc]
lemma subst_box {F : PlanePoly} {d e : ℕ} (deg : F.totalDegree ≤ d) {A B D : Bi}
    (ha : Box e A) (hb : Box e B) (hd : Box e D) : Box (e*d) (subst F d A B D) := by
  apply box_sum
  intro m hm
  have total := exponent_bound deg hm
  have ex : m 0 + m 1 + (d-(m 0+m 1)) = d := by omega
  have sum : 0+e*(m 0)+e*(m 1)+e*(d-(m 0+m 1)) = e*d := by
    rw [zero_add,← Nat.mul_add,← Nat.mul_add,ex]
  rw [← sum]
  exact (((box_scalar _).mul (ha.pow _)).mul (hb.pow _)).mul (hd.pow _)
lemma subst_value {F : PlanePoly} {d : ℕ} (deg : F.totalDegree ≤ d) (x y u : ℝ) (p : Point)
    (A B D : Bi) (ha : evalAt x y A=u*p.1) (hb : evalAt x y B=u*p.2) (hd : evalAt x y D=u) :
    evalAt x y (subst F d A B D) = u^d*value F p := by
  rw [subst,map_sum,expansion,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have total := exponent_bound deg hm
  have powers : u^(m 0)*u^(m 1)*u^(d-(m 0+m 1))=u^d := by
    rw [← pow_add,← pow_add]; congr 1; omega
  simp only [map_mul,map_pow,eval_scalar,ha,hb,hd,mul_pow]
  linear_combination (F.coeff m*p.1^(m 0)*p.2^(m 1))*powers
lemma scale {d : ℕ} {P : Bi} (bd : Box d P) (c : ℝ) : Box d (P*scalar c) := by
  simpa using bd.mul (box_scalar c)
def pencil (F : PlanePoly) (d : ℕ) (p : Point) (s a : Bi) :=
  subst F d a (scalar p.2+s*(a-scalar p.1)) (scalar 1)
lemma pencil_box {F : PlanePoly} {d : ℕ} (deg : F.totalDegree ≤ d) (p : Point)
    {s a : Bi} (hs : Box 1 s) (ha : Box 1 a) : Box (2*d) (pencil F d p s a) := by
  apply subst_box deg (ha.mono (by decide)) _ ((box_scalar _).mono (by decide))
  exact ((box_scalar _).mono (by decide)).add (hs.mul (ha.sub ((box_scalar _).mono (by decide))))
def Along (p w : Point) (s : ℝ) : Prop := w.2=p.2+s*(w.1-p.1)
lemma pencil_value {F : PlanePoly} {d : ℕ} (deg : F.totalDegree ≤ d) (p w : Point)
    (x y : ℝ) (s a : Bi) (hx : evalAt x y a=w.1) (line : Along p w (evalAt x y s)) :
    evalAt x y (pencil F d p s a)=value F w := by
  have h := subst_value deg x y 1 w a (scalar p.2+s*(a-scalar p.1)) (scalar 1)
    (by simpa only [one_mul] using hx) (by simpa only [map_add,map_sub,map_mul,eval_scalar,hx,one_mul] using line.symm) (by simp)
  simpa only [one_pow,one_mul,pencil] using h
def junction (F : PlanePoly) (d : ℕ) (p q : Point) : Bi :=
  subst F d (scalar q.2-scalar p.2+input*scalar p.1-output*scalar q.1)
    (input*scalar q.2-output*scalar p.2+(input*output)*scalar (p.1-q.1)) (input-output)
lemma junction_box {F : PlanePoly} {d : ℕ} (deg : F.totalDegree ≤ d) (p q : Point) : Box (2*d) (junction F d p q) := by
  apply subst_box deg
  · exact (((((box_scalar _).sub (box_scalar _)).mono (by decide : 0 ≤ 1)).add (scale box_input _)).sub (scale box_output _)).mono (by decide)
  · exact (((scale box_input _).sub (scale box_output _)).mono (by decide : 1 ≤ 2)).add (scale (box_input.mul box_output) _)
  · exact (box_input.sub box_output).mono (by decide)
lemma junction_value {F : PlanePoly} {d : ℕ} (deg : F.totalDegree ≤ d) (p q w : Point) (s t : ℝ)
    (ps : Along p w s) (qt : Along q w t) : evalAt s t (junction F d p q)=(s-t)^d*value F w := by
  change w.2 = p.2+s*(w.1-p.1) at ps
  change w.2 = q.2+t*(w.1-q.1) at qt
  apply subst_value deg s t (s-t) w
  · simp only [map_add,map_mul,map_sub,eval_scalar,eval_input,eval_output]
    linear_combination ps-qt
  · simp only [map_add,map_mul,map_sub,eval_scalar,eval_input,eval_output]
    linear_combination t*ps-s*qt
  · simp
def gradient (p w : Point) := (w.2-p.2)/(w.1-p.1)
lemma through (p w : Point) (ne : w.1 ≠ p.1) : Along p w (gradient p w) := by
  unfold Along gradient; field_simp [sub_ne_zero.mpr ne]; ring
def VerticalRegular (F : PlanePoly) (x : ℝ) : Prop := ∃ v : ℝ, value F (x,v) ≠ 0
lemma start_nonzero {F : PlanePoly} {d : ℕ} (deg : F.totalDegree ≤ d) (p : Point) (x : ℝ)
    (ne : x ≠ p.1) (regular : VerticalRegular F x) : specialize (pencil F d p output input) x ≠ 0 := by
  obtain ⟨v,hv⟩ := regular
  let s := gradient p (x,v)
  have h := pencil_value deg p (x,v) x s output input (by simp) (by simpa only [eval_output] using through p (x,v) ne)
  intro hz; apply hv; rw [← h]; change (specialize _ x).eval s=0; rw [hz]; simp
lemma junction_nonzero {F : PlanePoly} {d : ℕ} (deg : F.totalDegree ≤ d) (p q : Point) (s : ℝ)
    (outside : value F p ≠ 0) (diffX : p.1 ≠ q.1) (valid : s ≠ gradient q p) :
    specialize (junction F d p q) s ≠ 0 := by
  let t := gradient q p
  have h := junction_value deg p q p s t (by simp [Along]) (through q p diffX)
  intro hz
  apply (mul_ne_zero (pow_ne_zero d (sub_ne_zero.mpr valid)) outside)
  rw [← h]; change (specialize _ s).eval t=0; rw [hz]; simp
lemma end_nonzero {F : PlanePoly} {d : ℕ} (deg : F.totalDegree ≤ d) (q : Point) (t : ℝ)
    (outside : value F q ≠ 0) : specialize (pencil F d q input output) t ≠ 0 := by
  have h := pencil_value deg q q t q.1 input output (by simp) (by simp [Along])
  intro hz; apply outside; rw [← h]; change (specialize _ t).eval q.1=0; rw [hz]; simp
end Erdos101SecantCoordinates
end
noncomputable section
namespace Erdos101PairedSecants
open Erdos101SecantOrder Erdos101SecantCuts Erdos101SecantPolynomials Erdos101SecantCoordinates
open Erdos101SecantBlocks Erdos101Parabola Erdos101OrderedGrid
open scoped Classical
abbrev Sig (b : ℕ) := Fin (b+1) → SignType
abbrev Tags (b : ℕ) := Sig b × Sig b × Sig b
def boxConstant (d : ℕ) :=
  let b := 2*d
  let k := (b+1)*b
  (3^(b+1))^3*(2*(k*(k*k)+2))
def RegularRecord (F : PlanePoly) (p q : Point) (a b : ℝ) : Prop :=
  ∃ u v w : Point, ∃ s t : ℝ, u.1=a ∧ v.1=b ∧ value F u=0 ∧ value F v=0 ∧ value F w=0 ∧
    Along p u s ∧ Along p w s ∧ Along q w t ∧ Along q v t ∧
    a ≠ p.1 ∧ VerticalRegular F a ∧ s ≠ gradient q p
theorem regular_blocks {F : PlanePoly} {d : ℕ} (degree : F.totalDegree ≤ d) (p q : Point)
    (outside : value F p ≠ 0) (outside' : value F q ≠ 0) (diffX : p.1 ≠ q.1)
    (X : Finset ℝ) (P : Finset (ℝ × ℝ)) (inside : P ⊆ X ×ˢ X)
    (records : ∀ e ∈ P, RegularRecord F p q e.1 e.2) (k : ℕ) :
    (occupied (P.image (ranks X)) k).card ≤ boxConstant d*(X.card/k+1) := by
  classical
  let b := 2*d
  let K := (b+1)*b
  let A := pencil F d p output input
  let B := junction F d p q
  let C := pencil F d q input output
  let link (P : Bi) (c : Sig b) := Branch (specialize P) b c
  let chain (c : Tags b) (a z : ℝ) := ∃ t, (∃ s, link A c.1 a s ∧ link B c.2.1 s t) ∧ link C c.2.2 t z
  have pulls (c : Tags b) : Pulls (chain c) (K*(K*K)) := compose
    (compose (polynomial_pulls A (pencil_box degree p box_output box_input) c.1)
      (polynomial_pulls B (junction_box degree p q) c.2.1))
    (polynomial_pulls C (pencil_box degree q box_input box_output) c.2.2)
  have hits (e : ℝ × ℝ) (he : e ∈ P) : ∃ c, chain c e.1 e.2 := by
    obtain ⟨u,v,w,s,t,ua,vb,uf,vf,wf,pu,pw,qw,qv,px,regular,pq⟩ := records e he
    have ra : (specialize A e.1).eval s=0 := by
      change evalAt e.1 s A=0
      exact (pencil_value degree p u e.1 s output input (by simpa using ua.symm) (by simpa using pu)).trans uf
    have rb : (specialize B s).eval t=0 := by
      change evalAt s t B=0
      rw [show evalAt s t B=(s-t)^d*value F w from junction_value degree p q w s t pw qw,wf,mul_zero]
    have rc : (specialize C t).eval e.2=0 := by
      change evalAt t e.2 C=0
      exact (pencil_value degree q v t e.2 input output (by simpa using vb.symm) (by simpa using qv)).trans vf
    refine ⟨(code b (specialize A e.1) s,code b (specialize B s) t,code b (specialize C t) e.2),t,?_,?_⟩
    · exact ⟨s,⟨start_nonzero degree p e.1 px regular,ra,rfl⟩,⟨junction_nonzero degree p q s outside diffX pq,rb,rfl⟩⟩
    · exact ⟨end_nonzero degree q t outside',rc,rfl⟩
  have result := colored_occupied chain pulls X P inside hits k
  have tags : Fintype.card (Tags b)=(3^(b+1))^3 := by
    have signs : Fintype.card SignType=3 := by decide
    simp only [Tags,Sig,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,signs]
    ring
  simpa only [tags,boxConstant,b,K] using result
def Paired (F : PlanePoly) (p q : Point) (a b : ℝ) : Prop :=
  ∃ u v w : Point, u.1=a ∧ v.1=b ∧ value F u=0 ∧ value F v=0 ∧ value F w=0 ∧
    w ∈ line[ℝ,p,u] ∧ w ∈ line[ℝ,q,v]
lemma along_line (p u w : Point) (xu : u.1 ≠ p.1) (onLine : w ∈ line[ℝ,p,u]) :
    Along p w (gradient p u) := by
  have det : (w.2-p.2)*(u.1-p.1)=(u.2-p.2)*(w.1-p.1) := by
    obtain ⟨z,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp onLine
    rw [← eq]; simp only [AffineMap.lineMap_apply_module,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]; ring
  unfold Along Erdos101SecantCoordinates.gradient
  field_simp [sub_ne_zero.mpr xu]; nlinarith only [det]
lemma remove_strips {F : PlanePoly} {d : ℕ} (degree : F.totalDegree ≤ d) (p q : Point)
    (outside : value F p ≠ 0) : ∃ Z : Finset ℝ, Z.card ≤ 4*d+1 ∧
    ∀ {a b : ℝ}, Paired F p q a b → a ∈ Z ∨ b=q.1 ∨ RegularRecord F p q a b := by
  classical
  let f := fun s => specialize (pencil F d p input output) s
  let t := gradient q p
  have degreeF (s : ℝ) : (f s).natDegree ≤ 2*d := Polynomial.natDegree_map_le.trans (pencil_box degree p box_input box_output).1
  have lim (s : ℝ) : (f s).roots.toFinset.card ≤ 2*d :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (degreeF s))
  let Z := insert p.1 ((f 0).roots.toFinset ∪ (f t).roots.toFinset)
  have bound : Z.card ≤ 4*d+1 := calc
    _ ≤ ((f 0).roots.toFinset ∪ (f t).roots.toFinset).card+1 := Finset.card_insert_le ..
    _ ≤ ((f 0).roots.toFinset.card+(f t).roots.toFinset.card)+1 := Nat.add_le_add_right (Finset.card_union_le ..) _
    _ ≤ _ := by have a := lim 0; have b := lim t; omega
  refine ⟨Z,bound,?_⟩
  intro a b paired
  by_cases bad : a ∈ Z
  · exact Or.inl bad
  by_cases right : b=q.1
  · exact Or.inr (Or.inl right)
  right; right
  obtain ⟨u,v,w,ua,vb,uf,vf,wf,pu,qv⟩ := paired
  have px : a ≠ p.1 := fun e => bad (e ▸ Finset.mem_insert_self ..)
  have xu : u.1 ≠ p.1 := ua ▸ px
  have xv : v.1 ≠ q.1 := vb ▸ right
  have avoids₀ : (f 0).eval a ≠ 0 := by
    intro h
    exact bad (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (end_nonzero degree p 0 outside)).mpr h))))
  have avoids : (f t).eval a ≠ 0 := by
    intro h
    exact bad (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (end_nonzero degree p t outside)).mpr h))))
  have regular : VerticalRegular F a := by
    refine ⟨p.2,?_⟩
    have he := pencil_value degree p (a,p.2) 0 a input output (by simp) (by simp [Along])
    exact he ▸ avoids₀
  let s := gradient p u
  have actual := through p u xu
  have distinct : s ≠ t := by
    intro eq; apply avoids
    have he := pencil_value degree p u t a input output (by simpa using ua.symm) (by
      simpa only [eval_input,← eq] using actual)
    exact he.trans uf
  exact ⟨u,v,w,s,gradient q v,ua,vb,uf,vf,wf,actual,along_line p u w xu pu,
    along_line q v w xv qv,through q v xv,px,regular,distinct⟩
theorem paired_secant_blocks {F : PlanePoly} {d : ℕ} (degree : F.totalDegree ≤ d) (p q : Point)
    (outside : value F p ≠ 0) (outside' : value F q ≠ 0) (diffX : p.1 ≠ q.1)
    (X : Finset ℝ) (P : Finset (ℝ × ℝ)) (inside : P ⊆ X ×ˢ X)
    (records : ∀ e ∈ P, Paired F p q e.1 e.2) (k : ℕ) :
    (occupied (P.image (ranks X)) k).card ≤ (boxConstant d+4*d+2)*(X.card/k+1) := by
  classical
  obtain ⟨Z,zsmall,classify⟩ := remove_strips degree p q outside
  let good := P.filter (fun e => RegularRecord F p q e.1 e.2)
  let G := occupied (good.image (ranks X)) k
  have goodCount : G.card ≤ boxConstant d*(X.card/k+1) := regular_blocks degree p q outside outside' diffX X good
    ((Finset.filter_subset ..).trans inside) (fun _ h => (Finset.mem_filter.mp h).2) k
  let side := Finset.range (X.card/k+1)
  let bucket (x : ℝ) := rank X x/k
  have onSide (x : ℝ) (hx : x∈X) : bucket x ∈ side :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt_card X hx).le))
  let cols := Z.image bucket
  let leftStrip := cols ×ˢ side
  let rightStrip := side ×ˢ {bucket q.1}
  have cover : occupied (P.image (ranks X)) k ⊆ (G ∪ leftStrip) ∪ rightStrip := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hw
    have ends := Finset.mem_product.mp (inside he)
    rcases classify (records e he) with hz | eq | regular
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz,onSide _ ends.2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨onSide _ ends.1,Finset.mem_singleton.mpr (congrArg bucket eq)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,regular⟩ : e∈good))))
  have leftCount : leftStrip.card ≤ (4*d+1)*(X.card/k+1) := by
    dsimp only [leftStrip,side]; rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans zsmall)
  have rightCount : rightStrip.card=X.card/k+1 := by simp [rightStrip,side]
  have union := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le G leftStrip) rightStrip.card))
  rw [rightCount] at union
  nlinarith only [union,leftCount,goodCount]
end Erdos101PairedSecants
end
noncomputable section
namespace Erdos101SecantShear
open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101PairedSecants Erdos101Parabola Erdos101OrderedGrid
open scoped Classical
def shear (r : ℝ) (p : (EuclideanSpace ℝ (Fin 2))) : Point := (p 0+r*p 1,p 1)
theorem separating (S : Finset (EuclideanSpace ℝ (Fin 2))) : ∃ r : ℝ, (S : Set (EuclideanSpace ℝ (Fin 2))).InjOn (fun p => (shear r p).1) := by
  classical
  let slope (e : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) := (e.2 0-e.1 0)/(e.1 1-e.2 1)
  obtain ⟨r,avoid⟩ := Infinite.exists_notMem_finset (S.offDiag.image slope)
  refine ⟨r,?_⟩
  intro a ha b hb eq
  change a 0+r*a 1=b 0+r*b 1 at eq
  by_cases second : a 1=b 1
  · have first : a 0=b 0 := by rw [second] at eq; linarith
    ext i; fin_cases i
    · exact first
    · exact second
  · exfalso; apply avoid
    have ne : a ≠ b := fun e => second (e ▸ rfl)
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr second)).mpr
    nlinarith only [eq]
def transformed (F : PlanePoly) (r : ℝ) : PlanePoly :=
  ∑ m ∈ F.support, C (F.coeff m)*(X 0 + C (-r)*X 1)^(m 0)*(X 1)^(m 1)
theorem transformed_degree (F : PlanePoly) (r : ℝ) : (transformed F r).totalDegree ≤ F.totalDegree := by
  have left : (X 0 + C (-r)*X 1 : PlanePoly).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) _)
    exact (totalDegree_mul ..).trans (by simp)
  apply totalDegree_finsetSum_le
  intro m hm
  have ex : (m.sum fun _ e => e) = m 0 + m 1 := by rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  have a := (totalDegree_pow (X 0 + C (-r)*X 1 : PlanePoly) (m 0)).trans (Nat.mul_le_mul_left _ left)
  have b := totalDegree_pow (X 1 : PlanePoly) (m 1)
  have e := (totalDegree_mul (C (F.coeff m)*(X 0+C (-r)*X 1)^(m 0)) ((X 1)^(m 1))).trans
    (Nat.add_le_add (totalDegree_mul ..) b)
  simp only [totalDegree_C,zero_add,totalDegree_X,Nat.mul_one] at a e
  exact e.trans ((Nat.add_le_add_right a _).trans (ex ▸ le_totalDegree hm))
theorem transformed_value (F : PlanePoly) (r : ℝ) (p : (EuclideanSpace ℝ (Fin 2))) : value (transformed F r) (shear r p) = eval (fun i => p i) F := by
  have expanded := congrArg (eval (fun i => p i)) F.as_sum
  rw [expanded,value,transformed,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp only [map_mul,map_add,map_pow,eval_C,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
    shear,neg_mul]
  ring
lemma shear_line {x y z : (EuclideanSpace ℝ (Fin 2))} (r : ℝ) (onLine : z ∈ line[ℝ,x,y]) : shear r z ∈ line[ℝ,shear r x,shear r y] := by
  obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp onLine
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨s,?_⟩
  rw [← hs]
  ext <;> simp [shear,AffineMap.lineMap_apply_module]
  ring
def Shared (F : PlanePoly) (p q x z : (EuclideanSpace ℝ (Fin 2))) : Prop :=
  eval (fun i => x i) F = 0 ∧ eval (fun i => z i) F = 0 ∧
  ∃ w : (EuclideanSpace ℝ (Fin 2)), eval (fun i => w i) F = 0 ∧ w ∈ line[ℝ,p,x] ∧ w ∈ line[ℝ,q,z]
def records (r : ℝ) (E : Finset ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))) := E.image (fun e => ((shear r e.1).1,(shear r e.2).1))
theorem configuration_blocks (S : Finset (EuclideanSpace ℝ (Fin 2))) : ∃ r : ℝ,
    (S : Set (EuclideanSpace ℝ (Fin 2))).InjOn (fun p => (shear r p).1) ∧ ∀ (F : PlanePoly) (d : ℕ), F.totalDegree ≤ d →
    ∀ p∈S, ∀ q∈S, p ≠ q → eval (fun i => p i) F ≠ 0 → eval (fun i => q i) F ≠ 0 →
    ∀ E : Finset ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))), E ⊆ S ×ˢ S → (∀ e∈E, Shared F p q e.1 e.2) → ∀ k : ℕ,
      (occupied ((records r E).image (ranks (S.image (fun p => (shear r p).1)))) k).card ≤
        (boxConstant d+4*d+2)*(S.card/k+1) := by
  classical
  obtain ⟨r,sep⟩ := separating S
  refine ⟨r,sep,?_⟩
  intro F d deg p hp q hq ne op oq E inside data k
  let X := S.image (fun p => (shear r p).1)
  have card : X.card=S.card := Finset.card_image_of_injOn sep
  have subset : records r E ⊆ X ×ˢ X := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    have ends := Finset.mem_product.mp (inside he)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ends.1,Finset.mem_image_of_mem _ ends.2⟩
  rw [← card]
  apply paired_secant_blocks ((transformed_degree F r).trans deg) (shear r p) (shear r q)
    ((transformed_value F r p).trans_ne op) ((transformed_value F r q).trans_ne oq) (fun h => ne (sep hp hq h)) X _ subset
  intro a ha
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨left,right,w,curve,first,second⟩ := data e he
  exact ⟨shear r e.1,shear r e.2,shear r w,rfl,rfl,(transformed_value ..).trans left,
    (transformed_value ..).trans right,(transformed_value ..).trans curve,shear_line r first,shear_line r second⟩
end Erdos101SecantShear
end
noncomputable section
namespace Erdos101SecantFrame
open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantShear Erdos101PairedSecants
open Erdos101Parabola Erdos101OrderedGrid Erdos101SecantSamples
open scoped Classical
abbrev Pair := (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))
def Proper (F : PlanePoly) (e v : Pair) : Prop :=
  eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧ ∃ w : (EuclideanSpace ℝ (Fin 2)),
    eval (fun i => w i) F=0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ,e.1,e.2] ∧
    w ∈ line[ℝ,e.1,v.1] ∧ w ∈ line[ℝ,e.2,v.2]
lemma shared_of_proper {F : PlanePoly} {e v : Pair} (h : Proper F e v) : Shared F e.1 e.2 v.1 v.2 := by
  obtain ⟨x,z,w,y,_,_,_,a,b⟩ := h
  exact ⟨x,z,w,y,a,b⟩
lemma pivot_of_proper {F : PlanePoly} {e v : Pair} (h : Proper F e v) : hasPivot F e.1 e.2 v.1 v.2 := by
  obtain ⟨_,_,w,hit,_,distinct,_,first,second⟩ := h
  have eq : line[ℝ,v.2,w] = line[ℝ,e.2,v.2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) second distinct.symm
  exact ⟨w,hit,first,eq ▸ left_mem_affineSpan_pair ..⟩
def FrameIn (W : Finset Pair) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, ∃ d ∈ W,
    independentTriple Prod.fst Prod.snd a b c ∧ independentTriple Prod.fst Prod.snd a b d ∧
    independentTriple Prod.fst Prod.snd a c d ∧ independentTriple Prod.fst Prod.snd b c d
theorem shared_frame (S : Finset (EuclideanSpace ℝ (Fin 2))) (F : PlanePoly) {d : ℕ} (degree : F.totalDegree ≤ d)
    (cap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) (A : Finset Pair) (active : A.Nonempty)
    (E : Pair → Finset Pair) (centers : ∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧
      eval (fun i => e.1 i) F ≠ 0 ∧ eval (fun i => e.2 i) F ≠ 0)
    (inside : ∀ e∈A, E e ⊆ S ×ˢ S) (data : ∀ e∈A, ∀ v∈E e, Proper F e v)
    (matching : ∀ e∈A, Set.InjOn Prod.fst (E e : Set Pair) ∧ Set.InjOn Prod.snd (E e : Set Pair))
    {t k m : ℕ} (sample : 25 ≤ m) (hk : 0 < k) (size : k ≤ S.card) (enough : 4*t*m*(boxConstant d+4*d+2) ≤ k)
    (space : m ≤ (grid S.card).card) (rich : ∀ e∈A, S.card ≤ t*(E e).card) :
    ∃ W : Finset Pair, ∃ J ⊆ A, W ⊆ S ×ˢ S ∧ W.card=m ∧ FrameIn W ∧
      Set.InjOn Prod.fst (W : Set Pair) ∧ Set.InjOn Prod.snd (W : Set Pair) ∧
      (∀ e∈J, W ⊆ E e) ∧ A.card ≤ 8*t*k^(2+2*m)*d^3*(J.image Prod.fst).card*S.card := by
  classical
  obtain ⟨r,inj,box⟩ := configuration_blocks S
  let X := S.image (fun p => (shear r p).1)
  let view (v : Pair) := ((shear r v.1).1,(shear r v.2).1)
  let key (v : Pair) := ranks X (view v)
  let G (e : Pair) := (E e).image key
  have xc : X.card=S.card := Finset.card_image_of_injOn inj
  have viewIn {v : Pair} (hi : v ∈ S ×ˢ S) : view v ∈ X ×ˢ X := by
    have mem := Finset.mem_product.mp hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ mem.1,Finset.mem_image_of_mem _ mem.2⟩
  have unique : Set.InjOn key (↑(S ×ˢ S) : Set Pair) := by
    intro u hu v hv eq
    have same := ranks_inj X (viewIn hu) (viewIn hv) eq
    have us := Finset.mem_product.mp hu
    have vs := Finset.mem_product.mp hv
    change ((shear r u.1).1,(shear r u.2).1)=((shear r v.1).1,(shear r v.2).1) at same
    obtain ⟨a,b⟩ := Prod.mk.inj same
    exact Prod.ext (inj us.1 vs.1 a) (inj us.2 vs.2 b)
  have gd (e : Pair) (he : e∈A) : G e ⊆ grid S.card := by
    intro w hw; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have vv := Finset.mem_product.mp (viewIn (inside e he hv))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((rank_lt_card X vv.1).trans_le xc.le),
      Finset.mem_range.mpr ((rank_lt_card X vv.2).trans_le xc.le)⟩
  have small (e : Pair) (he : e∈A) : (occupied (G e) k).card ≤ (boxConstant d+4*d+2)*(S.card/k+1) := by
    obtain ⟨ps,qs,ne,op,oq⟩ := centers e he
    have bound := box F d degree _ ps _ qs ne op oq (E e) (inside e he) (fun v hv => shared_of_proper (data e he v hv)) k
    simpa only [G,key,view,X,records,Finset.image_image,Function.comp_def] using bound
  have many (e : Pair) (he : e∈A) : S.card ≤ t*(G e).card := by
    rw [show (G e).card=(E e).card from Finset.card_image_of_injOn (unique.mono (Finset.coe_subset.mpr (inside e he)))]
    exact rich e he
  obtain ⟨T,_,sz,count⟩ := repeated_sample A G hk size enough space gd small many
  let J := A.filter (fun e => T ⊆ G e)
  have jp : J.Nonempty := by
    by_contra! empty
    have z : J.card=0 := Finset.card_eq_zero.mpr empty
    change A.card ≤ 8*t*k^(2+2*m)*J.card*S.card at count
    rw [z,mul_zero,zero_mul] at count
    exact (not_lt_of_ge count) (Finset.card_pos.mpr active)
  obtain ⟨e₀,h₀⟩ := jp
  have inA := (Finset.mem_filter.mp h₀).1
  let W := (E e₀).filter (fun v => key v ∈ T)
  have sub : W ⊆ E e₀ := Finset.filter_subset ..
  have gridW : W.image key=T := by
    ext w
    constructor
    · rintro hw; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw; exact (Finset.mem_filter.mp hv).2
    · intro hw; obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp ((Finset.mem_filter.mp h₀).2 hw)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,eq ▸ hw⟩,eq⟩
  have inS := sub.trans (inside e₀ inA)
  have ws : W.card=m := by
    rw [← Finset.card_image_of_injOn (s := W) (unique.mono (Finset.coe_subset.mpr inS)),gridW,sz]
  have common (e : Pair) (he : e∈J) : W ⊆ E e := by
    intro v hv
    have hev := Finset.mem_filter.mp he
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp (hev.2 (Finset.mem_filter.mp hv).2)
    exact (unique (inside e hev.1 hu) (inS hv) eq) ▸ hu
  have frame : FrameIn W := simultaneous_frames W S Prod.fst Prod.snd (fun v hv => Finset.mem_product.mp (inS hv))
    cap ((matching e₀ inA).1.mono (Finset.coe_subset.mpr sub)) ((matching e₀ inA).2.mono (Finset.coe_subset.mpr sub)) (sample.trans ws.ge)
  have hasFrame := frame
  obtain ⟨a,ha,b,hb,c,hc,u,hu,abc,_,_,_⟩ := frame
  have fiber := sample_first_centers F J Prod.fst Prod.snd a b c abc.2
    (fun e he => (centers e (Finset.mem_filter.mp he).1).2.2.2.1) (fun e he =>
      ⟨pivot_of_proper (data _ (Finset.mem_filter.mp he).1 _ (common e he ha)),
       pivot_of_proper (data _ (Finset.mem_filter.mp he).1 _ (common e he hb)),
       pivot_of_proper (data _ (Finset.mem_filter.mp he).1 _ (common e he hc))⟩)
  refine ⟨W,J,Finset.filter_subset ..,inS,ws,hasFrame,(matching e₀ inA).1.mono (Finset.coe_subset.mpr sub),
    (matching e₀ inA).2.mono (Finset.coe_subset.mpr sub),common,?_⟩
  have total := fiber.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left degree 3))
  calc
    _ ≤ 8*t*k^(2+2*m)*J.card*S.card := count
    _ ≤ (8*t*k^(2+2*m))*(d^3*(J.image Prod.fst).card)*S.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ total)
    _ = _ := by ring
end Erdos101SecantFrame
end
noncomputable section
namespace Erdos101SecantPencils
open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantFrame
open scoped Classical
def Row (S : Finset (EuclideanSpace ℝ (Fin 2))) (F : PlanePoly) (p : (EuclideanSpace ℝ (Fin 2))) (D : Finset (EuclideanSpace ℝ (Fin 2))) (c : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) : Prop :=
  D ⊆ S ∧ Set.InjOn c D ∧ ∀ w∈D, c w ∈ S ∧ eval (fun i => w i) F=0 ∧
    eval (fun i => c w i) F=0 ∧ w ≠ c w ∧ w ∈ line[ℝ,p,c w] ∧
    line[ℝ,p,c w] ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))
theorem row_of_lines (S : Finset (EuclideanSpace ℝ (Fin 2))) (F : PlanePoly) (p : (EuclideanSpace ℝ (Fin 2))) (outside : eval (fun i => p i) F ≠ 0)
    (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (lines : ∀ L∈A, p∈L ∧ L∈linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      2 ≤ (S.filter (fun x => x∈L ∧ eval (fun i => x i) F=0)).card) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin 2)), ∃ c : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)), D.card=A.card ∧ Row S F p D c := by
  classical
  have endpoints (L : A) : ∃ w∈S, ∃ u∈S, eval (fun i => w i) F=0 ∧ eval (fun i => u i) F=0 ∧
      w ≠ u ∧ w ∈ L.val ∧ u ∈ L.val := by
    obtain ⟨w,hw,u,hu,ne⟩ := Finset.one_lt_card.mp (lines L L.property).2.2
    obtain ⟨sw,lw,fw⟩ := Finset.mem_filter.mp hw
    obtain ⟨su,lu,fu⟩ := Finset.mem_filter.mp hu
    exact ⟨w,sw,u,su,fw,fu,ne,lw,lu⟩
  choose w ws u us fw fu distinct wl ul using endpoints
  have identify (L : A) {x : (EuclideanSpace ℝ (Fin 2))} (mem : x∈L.val) (zero : eval (fun i => x i) F=0) : line[ℝ,p,x]=L.val := by
    obtain ⟨pl,four,_⟩ := lines L L.property
    have ne : p ≠ x := by rintro rfl; exact outside zero
    obtain ⟨⟨a,_,b,_,_,eq⟩,_⟩ := four
    rw [← eq] at pl mem ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne pl mem ne
  have wi : Function.Injective w := fun L M eq => Subtype.ext <| (identify L (wl L) (fw L)).symm.trans
    ((congrArg (fun x => line[ℝ,p,x]) eq).trans (identify M (wl M) (fw M)))
  have ui : Function.Injective u := fun L M eq => Subtype.ext <| (identify L (ul L) (fu L)).symm.trans
    ((congrArg (fun x => line[ℝ,p,x]) eq).trans (identify M (ul M) (fu M)))
  let D := A.attach.image w
  let c := Function.extend w u (fun _ => p)
  have cv (L : A) : c (w L)=u L := wi.extend_apply ..
  refine ⟨D,c,(Finset.card_image_of_injective _ wi).trans Finset.card_attach,?_,?_,?_⟩
  · intro v hv; obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hv; exact ws L
  · intro a ha b hb eq
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨M,_,rfl⟩ := Finset.mem_image.mp hb
    rw [cv,cv] at eq; exact congrArg w (ui eq)
  · intro v hv; obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hv
    rw [cv,identify L (ul L) (fu L)]
    exact ⟨us L,fw L,fu L,distinct L,wl L,(lines L L.property).2.1⟩
def pivots (e : Pair) (D : (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2))) := (D e.1 ∩ D e.2).filter (fun w => w ∉ line[ℝ,e.1,e.2])
def pairs (e : Pair) (D : (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2))) (c : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) :=
  (pivots e D).image (fun w => (c e.1 w,c e.2 w))
def Realized (S : Finset (EuclideanSpace ℝ (Fin 2))) (F : PlanePoly) (e v : Pair) : Prop :=
  eval (fun i => v.1 i) F=0 ∧ eval (fun i => v.2 i) F=0 ∧
  ∃ w∈S, eval (fun i => w i) F=0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ,e.1,e.2] ∧
    w ∈ line[ℝ,e.1,v.1] ∧ w ∈ line[ℝ,e.2,v.2] ∧
    line[ℝ,e.1,v.1] ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
    line[ℝ,e.2,v.2] ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))
lemma realized_proper {S F e v} (h : Realized S F e v) : Proper F e v := by
  obtain ⟨af,bf,w,_,wf,wa,wb,off,onP,onQ,_,_⟩ := h
  exact ⟨af,bf,w,wf,wa,wb,off,onP,onQ⟩
lemma pairs_from_rows {e : Pair} {S : Finset (EuclideanSpace ℝ (Fin 2))} {F : PlanePoly} {D : (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2))} {c : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))}
    (p : Row S F e.1 (D e.1) (c e.1)) (q : Row S F e.2 (D e.2) (c e.2)) :
    let E := pairs e D c
    E.card=(pivots e D).card ∧ E ⊆ S ×ˢ S ∧ (∀ v∈E, Realized S F e v) ∧
      Set.InjOn Prod.fst (E : Set Pair) ∧ Set.InjOn Prod.snd (E : Set Pair) := by
  classical
  let z (w : (EuclideanSpace ℝ (Fin 2))) := (c e.1 w,c e.2 w)
  have both {w} (h : w ∈ pivots e D) := Finset.mem_inter.mp (Finset.mem_filter.mp h).1
  have inj : Set.InjOn z (pivots e D) := fun _ ha _ hb eq => p.2.1 (both ha).1 (both hb).1 (congrArg Prod.fst eq)
  refine ⟨Finset.card_image_of_injOn inj,?_,?_,?_,?_⟩
  · intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨(p.2.2 w (both hw).1).1,(q.2.2 w (both hw).2).1⟩
  · intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,wf,af,wa,pa,fp⟩ := p.2.2 w (both hw).1
    obtain ⟨_,_,bf,wb,qb,fq⟩ := q.2.2 w (both hw).2
    exact ⟨af,bf,w,p.1 (both hw).1,wf,wa,wb,(Finset.mem_filter.mp hw).2,pa,qb,fp,fq⟩
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg z (p.2.1 (both hi).1 (both hj).1 eq)
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg z (q.2.1 (both hi).2 (both hj).2 eq)
lemma line_cap (S : Finset (EuclideanSpace ℝ (Fin 2))) (cap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) (a b : (EuclideanSpace ℝ (Fin 2))) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply cap (U : Set (EuclideanSpace ℝ (Fin 2))) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩
lemma discard_base_line {S : Finset (EuclideanSpace ℝ (Fin 2))} (cap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) (e : Pair) (D : (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)))
    (sub : D e.1 ⊆ S) : (D e.1 ∩ D e.2).card ≤ (pivots e D).card+4 := by
  classical
  let U := D e.1 ∩ D e.2
  let L := line[ℝ,e.1,e.2]
  have incl : U.filter (fun w => w∈L) ⊆ S.filter (fun w => w∈L) := by
    intro w hw; obtain ⟨mem,onLine⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨sub (Finset.mem_inter.mp mem).1,onLine⟩
  have atMost := (Finset.card_le_card incl).trans (line_cap S cap e.1 e.2)
  have sum := Finset.card_filter_add_card_filter_not (s := U) (fun w => w∈L)
  change U.card ≤ (U.filter (fun w => w∉L)).card+4
  omega
end Erdos101SecantPencils
end
noncomputable section
namespace Erdos101RichSecantSamples
open EuclideanGeometry MvPolynomial Erdos101SecantCoordinates Erdos101SecantShear
open Erdos101PairedSecants Erdos101SecantFrame Erdos101SecantPencils Erdos101Parabola Erdos101OrderedGrid
open scoped Classical
def Pattern (S T U : Finset (EuclideanSpace ℝ (Fin 2))) (F : PlanePoly) (W : Finset Pair) (m : ℕ) : Prop :=
  U ⊆ T ∧ W ⊆ S ×ˢ S ∧ W.card=m ∧ FrameIn W ∧ Set.InjOn Prod.fst (W : Set Pair) ∧
  Set.InjOn Prod.snd (W : Set Pair) ∧ ∀ p∈U, ∃ q∈T, p ≠ q ∧ ∀ v∈W, Realized S F (p,q) v
theorem shared_rows {d s m : ℕ} (hs : 0 < s) (largeSample : 25 ≤ m) :
    ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ S T : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card → T ⊆ S →
    NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) → ∀ F : PlanePoly, F.totalDegree ≤ d →
    (∀ p∈T, eval (fun i => p i) F ≠ 0) → S.card ≤ s*T.card →
    ∀ (D : (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2))) (c : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))),
      (∀ p∈T, Row S F p (D p) (c p) ∧ S.card ≤ s*(D p).card) →
      ∃ W U, Pattern S T U F W m ∧ S.card ≤ C*U.card := by
  classical
  let t := 2*s^4
  have ht : 0 < t := by dsimp [t]; positivity
  let b := boxConstant d+4*d+2
  have hb : 0 < b := by dsimp [b]; omega
  let k := 4*(2*t)*m*b
  have hm : 0 < m := by omega
  have hk : 0 < k := by dsimp [k]; positivity
  let L := 8*(2*t)*k^(2+2*m)*d^3
  refine ⟨t*(1+L),Nat.mul_pos ht (by omega),max (max k m) (8*t+1),?_⟩
  intro S T size sub cap F degree outside dense D c rows
  let n := S.card
  have hkN : k ≤ n := (le_max_left k m).trans ((le_max_left ..).trans size)
  have hmN : m ≤ n := (le_max_right k m).trans ((le_max_left ..).trans size)
  have cut : 8*t+1 ≤ n := (le_max_right ..).trans size
  have pos : 0 < n := by omega
  obtain ⟨r,sep⟩ := separating S
  let h (p : (EuclideanSpace ℝ (Fin 2))) := (shear r p).1
  let X := S.image h
  let Y (p : (EuclideanSpace ℝ (Fin 2))) := (D p).image h
  have inside (p : (EuclideanSpace ℝ (Fin 2))) (hp : p∈T) : D p ⊆ S := (rows p hp).1.1
  have xc : X.card=n := Finset.card_image_of_injOn sep
  have yc (p : (EuclideanSpace ℝ (Fin 2))) (hp : p∈T) : (Y p).card=(D p).card :=
    Finset.card_image_of_injOn (sep.mono (Finset.coe_subset.mpr (inside p hp)))
  have common (p q : (EuclideanSpace ℝ (Fin 2))) (hp : p∈T) (hq : q∈T) : (Y p ∩ Y q).card=(D p ∩ D q).card := by
    have both := Finset.union_subset (inside p hp) (inside q hq)
    have overlap := Finset.image_inter_of_injOn (D p) (D q) (sep.mono (by simpa using (Finset.coe_subset.mpr both)))
    change ((D p).image h ∩ (D q).image h).card=_
    rw [← overlap]
    exact Finset.card_image_of_injOn (sep.mono (Finset.coe_subset.mpr (Finset.inter_subset_left.trans (inside p hp))))
  let A := richPairs T Y n t
  have density {K : ℕ} (few : A.card ≤ K*n) : n ≤ t*(1+K) :=
    density_bound T X Y pos xc.le (Finset.card_le_card sub) (fun p hp => Finset.image_subset_image (inside p hp))
      dense (fun p hp => (yc p hp).symm ▸ (rows p hp).2) few
  have active : A.Nonempty := by
    by_contra! empty
    have zero : A.card=0 := Finset.card_eq_zero.mpr empty
    have hn := density (K := 0) (by simp [zero])
    simp at hn; omega
  have ends (e : Pair) (he : e∈A) := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have ne (e : Pair) (he : e∈A) : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2.1
  let E (e : Pair) := pairs e D c
  have points (e : Pair) (he : e∈A) := pairs_from_rows (rows _ (ends e he).1).1 (rows _ (ends e he).2).1
  have rich (e : Pair) (he : e∈A) : n ≤ (2*t)*(E e).card := by
    obtain ⟨hp,hq⟩ := ends e he
    have first : n ≤ t*(Y e.1 ∩ Y e.2).card := (Finset.mem_filter.mp he).2.2
    rw [common _ _ hp hq] at first
    have loss := Nat.mul_le_mul_left t (discard_base_line cap e D (inside _ hp))
    have count : (E e).card=(pivots e D).card := (points e he).1
    rw [count]
    nlinarith only [first,loss,cut]
  have space : m ≤ (grid n).card := by
    simp only [grid,Finset.card_product,Finset.card_range]
    exact hmN.trans (Nat.le_mul_of_pos_right _ pos)
  obtain ⟨W,J,JA,subW,count,frame,first,last,shared,bound⟩ := shared_frame S F degree cap A active E
    (fun e he => ⟨sub (ends e he).1,sub (ends e he).2,ne e he,outside _ (ends e he).1,outside _ (ends e he).2⟩)
    (fun e he => (points e he).2.1) (fun e he v hv => realized_proper ((points e he).2.2.1 v hv))
    (fun e he => (points e he).2.2.2) largeSample hk hkN le_rfl space rich
  let U := J.image Prod.fst
  have upper : n ≤ t*(1+L*U.card) := density bound
  have upos : 0 < U.card := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero] at upper
    simp at upper; omega
  refine ⟨W,U,⟨?_,subW,count,frame,first,last,?_⟩,?_⟩
  · intro p hp; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact (ends e (JA he)).1
  · intro p hp; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨e.2,(ends e (JA he)).2,ne e (JA he),fun v hv => (points e (JA he)).2.2.1 v (shared e he hv)⟩
  · exact upper.trans (by
      calc
        t*(1+L*U.card) ≤ t*(U.card+L*U.card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right upos _)
        _ = t*(1+L)*U.card := by ring)
theorem sample_from_four_lines (d m : ℕ) (largeSample : 25 ≤ m) (τ : ℝ) (positive : 0 < τ) :
    ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ S T : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ S.card → T ⊆ S →
    NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) → ∀ F : PlanePoly, F.totalDegree ≤ d →
    (∀ p∈T, eval (fun i => p i) F ≠ 0) → τ*S.card ≤ T.card →
    (∀ p∈T, ∃ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), τ*S.card ≤ A.card ∧
      ∀ L∈A, p∈L ∧ L∈linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
        2 ≤ (S.filter (fun x => x∈L ∧ eval (fun i => x i) F=0)).card) →
    ∃ W U, Pattern S T U F W m ∧ S.card ≤ C*U.card := by
  classical
  obtain ⟨s,hs⟩ := exists_nat_gt (1/τ)
  have sp : 0 < s := by exact_mod_cast (lt_trans (one_div_pos.mpr positive) hs)
  have scale : 1 ≤ (s : ℝ)*τ := (div_le_iff₀ positive).mp hs.le
  have natbound {n a : ℕ} (h : τ*n ≤ a) : n ≤ s*a := by
    exact_mod_cast (show (n : ℝ) ≤ (s : ℝ)*a from calc
      (n : ℝ) = 1*n := by ring
      _ ≤ ((s : ℝ)*τ)*n := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg n)
      _ = (s : ℝ)*(τ*n) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s))
  obtain ⟨C,cp,N,result⟩ := shared_rows (d := d) sp largeSample
  refine ⟨C,cp,N,?_⟩
  intro S T sn sub cap F deg outside many rich
  have chooseRow (p : (EuclideanSpace ℝ (Fin 2))) (hp : p∈T) : ∃ D : Finset (EuclideanSpace ℝ (Fin 2)), ∃ c : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)),
      Row S F p D c ∧ S.card ≤ s*D.card := by
    obtain ⟨A,amount,valid⟩ := rich p hp
    obtain ⟨D,c,sz,row⟩ := row_of_lines S F p (outside p hp) A valid
    exact ⟨D,c,row,sz ▸ natbound amount⟩
  choose! D c rows using chooseRow
  exact result S T sn sub cap F deg outside (natbound many) D c rows
end Erdos101RichSecantSamples
end
namespace Erdos101SecantComponents
open EuclideanGeometry MvPolynomial
open scoped Classical Pointwise
lemma irreducible_degree_pos {F : MvPolynomial (Fin 2) ℝ} (h : Irreducible F) :
    0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)
lemma count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (by simp)
    have hr : ∀ G ∈ s, Irreducible G := fun G hG => hs G (by simp [hG])
    have hn : s.prod ≠ 0 := fun he => (hr 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero hn]
    have := irreducible_degree_pos hF
    have := ih hr
    omega
lemma component_cover {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ G.totalDegree ≤ F.totalDegree) ∧
      ∀ p : (EuclideanSpace ℝ (Fin 2)), eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0 := by
  classical
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hirr : ∀ G ∈ s, Irreducible G := fun G hG => (hprime G hG).irreducible
  refine ⟨s.toFinset, (Multiset.toFinset_card_le _).trans ((count_factors_le_degree s hirr).trans
    (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF)), ?_, ?_⟩
  · intro G hG
    have hm := Multiset.mem_toFinset.mp hG
    exact ⟨hirr G hm,
      totalDegree_le_of_dvd_of_isDomain ((Multiset.dvd_prod hm).trans hassoc.dvd) hF⟩
  · intro p hp
    let e := eval (fun i => p i)
    have hz : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr hp
    rw [← Multiset.prod_hom s e] at hz
    obtain ⟨G, hG, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨G, Multiset.mem_toFinset.mpr hG, he⟩
lemma affine_polynomial_form {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ℝ, F = C c + C a * X 0 + C b * X 1 := by
  classical
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u ≠ 0 := by simp [u]
  have hv : v ≠ 0 := by simp [v]
  have huv : u ≠ v := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [u,v] at this
  refine ⟨F.coeff u, F.coeff v, F.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [C_apply, MvPolynomial.coeff_add, coeff_monomial]
  change F.coeff w = (if 0 = w then F.coeff 0 else 0) +
    (if u = w then F.coeff u else 0) + (if v = w then F.coeff v else 0)
  by_cases h0 : w = 0
  · simp [h0, hu, hv]
  by_cases h1 : w = u
  · simp [h1,hu.symm,huv.symm]
  by_cases h2 : w = v
  · simp [h2,hv.symm,huv]
  simp only [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  by_contra hne
  have he := (le_totalDegree (mem_support_iff.mpr hne)).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
  have hcases : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
  rcases hcases with h | h | h
  · apply h0
    ext i
    fin_cases i <;> simp [h]
  · apply h1
    ext i
    fin_cases i <;> simp [u,h]
  · apply h2
    ext i
    fin_cases i <;> simp [v,h]
lemma linear_zeros_collinear {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    (hd : F.totalDegree ≤ 1) :
    Collinear ℝ {p : (EuclideanSpace ℝ (Fin 2)) | eval (fun i => p i) F = 0} := by
  obtain ⟨a,b,c,rfl⟩ := affine_polynomial_form hd
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by rintro rfl; simp at hF
      exact ⟨0, 0, fun p hp => False.elim (hc (by simpa using hp))⟩
    refine ⟨!₂[0,-c/b], !₂[1,0], ?_⟩
    intro p hp
    have h : c + b*p 1 = 0 := by simpa using hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      exact (eq_div_iff hb).mpr (by linarith)
  · refine ⟨!₂[-c/a,0], !₂[-b/a,1], ?_⟩
    intro p hp
    have h : c + a * p 0 + b * p 1 = 0 := by simpa using hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      linarith
    · simp
lemma linear_component_card {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    (hd : F.totalDegree ≤ 1) {S : Finset (EuclideanSpace ℝ (Fin 2))} (hcap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (S.filter (fun p => eval (fun i => p i) F = 0)).card ≤ 4 := by
  by_contra! h
  obtain ⟨T, hT, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card by omega)
  apply hcap (T : Set (EuclideanSpace ℝ (Fin 2))) (Finset.coe_subset.mpr (hT.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hsize)
  exact Collinear.subset (fun p hp => (Finset.mem_filter.mp (hT hp)).2) (linear_zeros_collinear hF hd)
end Erdos101SecantComponents
noncomputable section
namespace Erdos101CurveIntersections
open EuclideanGeometry MvPolynomial
open scoped Classical
abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n
lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
def exponentEquiv (t : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
      (Σ k : Fin (t+1), Fin (k.val+1)) where
  toFun m :=
    ⟨⟨m.val 0 + m.val 1, by have := m.property; rw [exponent_sum] at this; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val-p.2.val], by
      rw [exponent_sum]
      change p.2.val + (p.1.val - p.2.val) ≤ t
      have := p.2.isLt
      have := p.1.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change m.val 0 + m.val 1 - m.val 0 = m.val 1
      omega
  right_inv p := by
    rcases p with ⟨⟨k,hk⟩,⟨j,hj⟩⟩
    change j < k+1 at hj
    have he : j + (k-j) = k := by omega
    apply Sigma.ext
    · exact Fin.ext he
    · exact (Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl
lemma twice_dimension (t : ℕ) :
    2 * Module.finrank ℝ (V t) = (t+1)*(t+2) := by
  classical
  change 2 * Module.finrank ℝ (restrictSupport ℝ {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ t}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  change 2 * Nat.card {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} = _
  rw [Nat.card_congr (exponentEquiv t), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith only [ih]
lemma pair_indicator {p q : (EuclideanSpace ℝ (Fin 2))} (hne : p ≠ q) :
    ∃ F : Poly, eval (fun i => p i) F = 1 ∧ eval (fun i => q i) F = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hne (by ext i; exact h i)
  exact ⟨C ((p i-q i)⁻¹) * (X i - C (q i)), by simp [sub_ne_zero.mpr hi], by simp⟩
lemma indicator (S : Finset (EuclideanSpace ℝ (Fin 2))) (p : S) :
    ∃ F : Poly, ∀ q : S, eval (fun i => q.val i) F = if p = q then 1 else 0 := by
  classical
  have factors (q : {q : S // q ≠ p}) :=
    pair_indicator (p := p.val) (q := q.val.val) (fun h => q.property (Subtype.ext h.symm))
  let L := fun q => (factors q).choose
  refine ⟨∏ q, L q, ?_⟩
  intro q
  rw [map_prod]
  by_cases he : p = q
  · subst q
    simp [show ∀ q, eval (fun i => p.val i) (L q) = 1 from fun q => (factors q).choose_spec.1]
  · rw [if_neg he]
    let j : {r : S // r ≠ p} := ⟨q, Ne.symm he⟩
    have hz : eval (fun i => q.val i) (L j) = 0 := (factors j).choose_spec.2
    exact Finset.prod_eq_zero (f := fun r => eval (fun i => q.val i) (L r)) (Finset.mem_univ j) hz
def evaluation (S : Finset (EuclideanSpace ℝ (Fin 2))) (n : ℕ) : V n →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi (fun p => (aeval (fun i => p.val i) : Poly →ₐ[ℝ] ℝ).toLinearMap.comp (V n).subtype)
lemma interpolation (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → Function.Surjective (evaluation S n) := by
  classical
  choose Q hQ using indicator S
  refine ⟨Finset.univ.sup (fun p => (Q p).totalDegree),?_⟩
  intro n hn f
  let P (p : S) : V n := ⟨Q p, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.le_sup (f := fun p => (Q p).totalDegree) (Finset.mem_univ p)).trans hn)⟩
  have hP (p q : S) : evaluation S n (P p) q = if p = q then 1 else 0 := hQ p q
  refine ⟨∑ p : S, f p • P p, ?_⟩
  ext q
  simp [map_sum,Finset.sum_apply,hP]
def multiples (F : Poly) (s n : ℕ) (h : F.totalDegree + s ≤ n) : V s →ₗ[ℝ] V n :=
  (((Algebra.lmul ℝ Poly) F).comp (V s).subtype).codRestrict (V n) (fun Q =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul F Q.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp Q.property) _).trans h)))
lemma multiples_injective (F : Poly) (hF : F ≠ 0) (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    Function.Injective (multiples F s n h) := by
  intro A B he
  exact Subtype.ext (mul_left_cancel₀ hF (congrArg Subtype.val he))
lemma multiples_vanish (S : Finset (EuclideanSpace ℝ (Fin 2))) (F : Poly)
    (hzero : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    LinearMap.range (multiples F s n h) ≤ LinearMap.ker (evaluation S n) := by
  rintro _ ⟨Q,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext p
  change eval (fun i => p.val i) (F * Q.val) = 0
  simp [hzero p p.property]
theorem card_common_zeros_le (S : Finset (EuclideanSpace ℝ (Fin 2))) (F G : MvPolynomial (Fin 2) ℝ)
    (hF : Irreducible F) (hdiv : ¬ F ∣ G)
    (hzF : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (hzG : ∀ p ∈ S, eval (fun i => p i) G = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨k,hk⟩ := interpolation S
  let d := F.totalDegree
  let e := G.totalDegree
  let t := d+e+k
  have hG : G ≠ 0 := by rintro rfl; exact hdiv (dvd_zero _)
  have hp : (F*G).totalDegree + k ≤ t := by
    rw [totalDegree_mul_of_isDomain hF.ne_zero hG]
  let f := multiples F (e+k) t (by dsimp [t,d]; omega)
  let g := multiples G (d+k) t (by dsimp [t,e]; omega)
  let j := multiples (F*G) k t hp
  have hinter : LinearMap.range f ⊓ LinearMap.range g ≤ LinearMap.range j := by
    rintro P ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    have hAB : F * A.val = G * B.val := congrArg Subtype.val (hA.trans hB.symm)
    have hFB : F ∣ G * B.val := ⟨A.val,hAB.symm⟩
    obtain ⟨R,hR⟩ := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hF).dvd_mul.mp hFB).resolve_left hdiv
    have hdegR : R.totalDegree ≤ k := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hdegB := (mem_restrictTotalDegree _ _ _).mp B.property
      rw [hR,totalDegree_mul_of_isDomain hF.ne_zero hR0] at hdegB
      exact Nat.le_of_add_le_add_left hdegB
    refine ⟨⟨R,(mem_restrictTotalDegree _ _ _).mpr hdegR⟩,Subtype.ext ?_⟩
    change (F*G)*R = P.val
    calc
      _ = G * B.val := by rw [hR]; ring
      _ = _ := congrArg Subtype.val hB
  have hker : LinearMap.range f ⊔ LinearMap.range g ≤ LinearMap.ker (evaluation S t) :=
    sup_le (multiples_vanish S F hzF ..) (multiples_vanish S G hzG ..)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  have hf : Function.Injective f := multiples_injective F hF.ne_zero ..
  have hg : Function.Injective g := multiples_injective G hG ..
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg] at hsum
  have heval := (evaluation S t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hk t (by dsimp [t]; omega)), finrank_top,
    Module.finrank_pi, Fintype.card_coe] at heval
  have hint := (Submodule.finrank_mono hinter).trans (LinearMap.finrank_range_le j)
  have hsub := Submodule.finrank_mono hker
  have hdim : S.card + Module.finrank ℝ (V (e+k)) + Module.finrank ℝ (V (d+k)) ≤
      Module.finrank ℝ (V t) + Module.finrank ℝ (V k) := by omega
  change S.card ≤ d*e
  dsimp [t] at hdim
  nlinarith only [hdim,twice_dimension (e+k),twice_dimension (d+k),twice_dimension (d+e+k),
    twice_dimension k]
end Erdos101CurveIntersections
end
noncomputable section
namespace Erdos101PencilConics
open EuclideanGeometry MvPolynomial
open scoped Classical
abbrev Poly := MvPolynomial (Fin 2) ℝ
def affineForm (a b c : ℝ) : Poly := C a*X 0 + C b*X 1 + C c
lemma affineForm_degree (a b c : ℝ) : (affineForm a b c).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans
  apply max_le
  · apply (totalDegree_add ..).trans
    exact max_le ((totalDegree_mul ..).trans (by simp)) ((totalDegree_mul ..).trans (by simp))
  · simp
lemma affineForm_eq_zero {a b c : ℝ} (h : affineForm a b c=0) : a=0 ∧ b=0 ∧ c=0 := by
  have h0 := congrArg (eval (![0,0] : Fin 2 → ℝ)) h
  have h1 := congrArg (eval (![1,0] : Fin 2 → ℝ)) h
  have h2 := congrArg (eval (![0,1] : Fin 2 → ℝ)) h
  simp [affineForm] at h0 h1 h2
  exact ⟨by linarith,by linarith,h0⟩
def conic (G : Fin 3 → Poly) (a : (EuclideanSpace ℝ (Fin 2))) : Poly := a 0 • G 0 + a 1 • G 1 + G 2
lemma conic_degree (G : Fin 3 → Poly) (hG : ∀ j, (G j).totalDegree ≤ 2) (a : (EuclideanSpace ℝ (Fin 2))) :
    (conic G a).totalDegree ≤ 2 := by
  apply (totalDegree_add ..).trans
  refine max_le ((totalDegree_add ..).trans (max_le ?_ ?_)) (hG 2)
  · rw [← C_mul']
    exact (totalDegree_mul ..).trans (by simpa using hG 0)
  · rw [← C_mul']
    exact (totalDegree_mul ..).trans (by simpa using hG 1)
lemma scalar_multiple {F P : Poly} (hF : F ≠ 0) (hdeg : 2 ≤ F.totalDegree)
    (hP : P.totalDegree ≤ 2) (hdiv : F ∣ P) : P ∈ Submodule.span ℝ ({F} : Set Poly) := by
  obtain ⟨Q,rfl⟩ := hdiv
  by_cases h0 : Q=0
  · simp [h0]
  rw [totalDegree_mul_of_isDomain hF h0] at hP
  have he := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree=0 by omega)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨Q.coeff 0,?_⟩
  rw [← C_mul',mul_comm,← he]
theorem pencil_centers_on_line (F : Poly) (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree)
    (G : Fin 3 → Poly) (hG : ∀ j, (G j).totalDegree ≤ 2)
    (hcross : X 0*G 0+X 1*G 1+G 2=0) (hn : ∃ j, G j ≠ 0) :
    ∃ L : Poly, L ≠ 0 ∧ L.totalDegree ≤ 1 ∧ ∀ a : (EuclideanSpace ℝ (Fin 2)),
      (∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), 2*F.totalDegree < Y.card ∧
        ∀ p ∈ Y, eval (fun i => p i) F=0 ∧ eval (fun i => p i) (conic G a)=0) →
      eval (fun i => a i) L=0 := by
  classical
  let V := Submodule.span ℝ ({F} : Set Poly)
  have hsome : ∃ j, G j ∉ V := by
    by_contra! hall
    choose c hc using fun j => Submodule.mem_span_singleton.mp (hall j)
    have hh : F*affineForm (c 0) (c 1) (c 2)=0 := by
      simp only [← hc,← C_mul'] at hcross
      unfold affineForm
      linear_combination hcross
    obtain ⟨h0,h1,h2⟩ := affineForm_eq_zero ((mul_eq_zero.mp hh).resolve_left hF.ne_zero)
    obtain ⟨j,hj⟩ := hn
    fin_cases j <;> apply hj <;> rw [← hc] <;> simp [h0,h1,h2]
  obtain ⟨j,hj⟩ := hsome
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hj
  let L := affineForm (f (G 0)) (f (G 1)) (f (G 2))
  refine ⟨L,?_,affineForm_degree ..,?_⟩
  · intro h
    obtain ⟨h0,h1,h2⟩ := affineForm_eq_zero h
    fin_cases j <;> contradiction
  · rintro a ⟨Y,hY,hz⟩
    have hdiv : F ∣ conic G a := by
      by_contra h
      have hb := Erdos101CurveIntersections.card_common_zeros_le Y F (conic G a) hF h
        (fun p hp => (hz p hp).1) (fun p hp => (hz p hp).2)
      have hd := Nat.mul_le_mul_left F.totalDegree (conic_degree G hG a)
      rw [mul_comm 2] at hY
      omega
    have hv := LinearMap.mem_ker.mp (hker (scalar_multiple hF.ne_zero hdeg (conic_degree G hG a) hdiv))
    simpa [L,conic,affineForm,mul_comm] using hv
theorem at_most_four_centers (S A : Finset (EuclideanSpace ℝ (Fin 2))) (hAS : A ⊆ S) (hcap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Poly) (hF : Irreducible F) (hdeg : 2 ≤ F.totalDegree)
    (G : Fin 3 → Poly) (hG : ∀ j, (G j).totalDegree ≤ 2)
    (hcross : X 0*G 0+X 1*G 1+G 2=0) (hn : ∃ j, G j ≠ 0)
    (hA : ∀ a ∈ A, ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), 2*F.totalDegree < Y.card ∧
        ∀ p ∈ Y, eval (fun i => p i) F=0 ∧ eval (fun i => p i) (conic G a)=0) :
    A.card ≤ 4 := by
  obtain ⟨L,hL,hd,hl⟩ := pencil_centers_on_line F hF hdeg G hG hcross hn
  have hs : A ⊆ S.filter (fun p => eval (fun i => p i) L=0) := fun p hp =>
    Finset.mem_filter.mpr ⟨hAS hp,hl p (hA p hp)⟩
  exact (Finset.card_le_card hs).trans
    (Erdos101SecantComponents.linear_component_card hL hd hcap)
def crossForms (P Q R : Poly) : Fin 3 → Poly :=
  ![X 1*R-Q,P-X 0*R,X 0*Q-X 1*P]
lemma crossForms_syzygy (P Q R : Poly) :
    X 0*crossForms P Q R 0 + X 1*crossForms P Q R 1 + crossForms P Q R 2=0 := by
  dsimp [crossForms]
  ring
lemma crossForms_degree {P Q R : Poly} (hP : P.totalDegree ≤ 1) (hQ : Q.totalDegree ≤ 1)
    (hR : R.totalDegree ≤ 1) (i : Fin 3) : (crossForms P Q R i).totalDegree ≤ 2 := by
  have prod_bound (j : Fin 2) (A : Poly) (h : A.totalDegree ≤ 1) :
      (X j*A).totalDegree ≤ 2 := (totalDegree_mul ..).trans (by rw [totalDegree_X]; omega)
  have sub_bound (A B : Poly) (ha : A.totalDegree ≤ 2) (hb : B.totalDegree ≤ 2) :
      (A-B).totalDegree ≤ 2 := (totalDegree_sub ..).trans (max_le ha hb)
  fin_cases i
  · exact sub_bound _ _ (prod_bound 1 R hR) (by omega)
  · exact sub_bound _ _ (by omega) (prod_bound 0 R hR)
  · exact sub_bound _ _ (prod_bound 0 Q hQ) (prod_bound 1 P hP)
end Erdos101PencilConics
end
namespace Erdos101HarmonicAxes
open EuclideanGeometry
open scoped Classical
theorem line_pair_bound (S : Finset (EuclideanSpace ℝ (Fin 2))) (hcap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) (p q : (EuclideanSpace ℝ (Fin 2))) :
    (S.filter (fun z => z ∈ line[ℝ,p,q])).offDiag.card ≤ 12 := by
  let T := S.filter (fun z => z ∈ line[ℝ,p,q])
  have ht : T.card ≤ 4 := by
    by_contra! hc
    obtain ⟨B,hB,h5⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hc)
    apply hcap (B : Set (EuclideanSpace ℝ (Fin 2))) (Finset.coe_subset.mpr (hB.trans (Finset.filter_subset ..)))
      B.finite_toSet (by simpa using h5)
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨p,q -ᵥ p,?_⟩
    intro z hz
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hB hz)).2
    exact ⟨t,ht.symm⟩
  change T.offDiag.card ≤ 12
  rw [Finset.offDiag_card]
  interval_cases k : T.card <;> decide
end Erdos101HarmonicAxes
noncomputable section
namespace Erdos101ProjectiveSecantCap
open EuclideanGeometry MvPolynomial Erdos101PencilConics
open Erdos101SecantComponents
open scoped Classical
lemma line_bound (S : Finset (EuclideanSpace ℝ (Fin 2))) (cap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) (a b : (EuclideanSpace ℝ (Fin 2))) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  have h := Erdos101HarmonicAxes.line_pair_bound S cap a b
  rw [Finset.offDiag_card] at h
  by_contra! more
  have prod := Nat.mul_le_mul_right (S.filter (fun p => p ∈ line[ℝ,a,b])).card more
  omega
theorem centers_bound (S A U : Finset (EuclideanSpace ℝ (Fin 2))) (anchors : A ⊆ S) (centers : U ⊆ S)
    (cap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) (F : Poly) (nonzero : F ≠ 0)
    (d : ℕ) (degree : F.totalDegree ≤ d) (large : 4*d < A.card)
    (G : Fin 3 → Poly) (quadratic : ∀ j, (G j).totalDegree ≤ 2)
    (syzygy : X 0*G 0+X 1*G 1+G 2=0) (nontrivial : ∃ j, G j ≠ 0)
    (hits : ∀ a∈A, ∀ p∈U, ∃ y∈S, p∈line[ℝ,a,y] ∧ eval (fun i => y i) F=0 ∧
      eval (fun i => y i) (conic G a)=0) : U.card ≤ 4*d*(4+2*d) := by
  classical
  obtain ⟨C,cc,factors,cover⟩ := component_cover nonzero
  let Y (H : Poly) (a : (EuclideanSpace ℝ (Fin 2))) := S.filter (fun y => eval (fun i => y i) H=0 ∧ eval (fun i => y i) (conic G a)=0)
  let bad (H : Poly) := A.filter (fun a => 2 ≤ H.totalDegree ∧ 2*H.totalDegree < (Y H a).card)
  have few (H : Poly) (hc : H∈C) : (bad H).card ≤ 4 := by
    by_cases high : 2 ≤ H.totalDegree
    · apply at_most_four_centers S (bad H) ((Finset.filter_subset ..).trans anchors) cap H
        (factors H hc).1 high G quadratic syzygy nontrivial
      intro a ha
      exact ⟨Y H a,(Finset.mem_filter.mp ha).2.2,fun y hy => (Finset.mem_filter.mp hy).2⟩
    · have empty : bad H=∅ := Finset.filter_eq_empty_iff.mpr (fun _ _ h => high h.1)
      simp [empty]
  have count : (C.biUnion bad).card ≤ 4*d := calc
    _ ≤ ∑ H∈C, (bad H).card := Finset.card_biUnion_le
    _ ≤ ∑ _H∈C, 4 := Finset.sum_le_sum few
    _ = 4*C.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 4 (cc.trans degree)
  obtain ⟨a,ha,good⟩ := Finset.not_subset.mp (show ¬ A ⊆ C.biUnion bad from
    fun sub => (not_le_of_gt large) ((Finset.card_le_card sub).trans count))
  have per (H : Poly) (hc : H∈C) : (Y H a).card ≤ 4+2*d := by
    by_cases high : 2 ≤ H.totalDegree
    · have bound : (Y H a).card ≤ 2*H.totalDegree := by
        by_contra! tooMany
        exact good (Finset.mem_biUnion.mpr ⟨H,hc,Finset.mem_filter.mpr ⟨ha,high,tooMany⟩⟩)
      have hd := (factors H hc).2.trans degree
      omega
    · have incl : Y H a ⊆ S.filter (fun y => eval (fun i => y i) H=0) := by
        intro y hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2.1⟩
      have bound := linear_component_card (factors H hc).1.ne_zero (by omega : H.totalDegree ≤ 1) cap
      exact ((Finset.card_le_card incl).trans bound).trans (by omega)
  let V := C.biUnion (fun H => Y H a)
  have vc : V.card ≤ d*(4+2*d) := calc
    _ ≤ ∑ H∈C, (Y H a).card := Finset.card_biUnion_le
    _ ≤ ∑ _H∈C, (4+2*d) := Finset.sum_le_sum per
    _ = C.card*(4+2*d) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (cc.trans degree)
  let pencil (y : (EuclideanSpace ℝ (Fin 2))) := S.filter (fun p => p∈line[ℝ,a,y])
  have inside : U ⊆ V.biUnion pencil := by
    intro p hp
    obtain ⟨y,ys,line,fy,gy⟩ := hits a ha p hp
    obtain ⟨H,hc,hy⟩ := cover y fy
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_biUnion.mpr ⟨H,hc,Finset.mem_filter.mpr ⟨ys,hy,gy⟩⟩,
      Finset.mem_filter.mpr ⟨centers hp,line⟩⟩
  calc
    _ ≤ (V.biUnion pencil).card := Finset.card_le_card inside
    _ ≤ ∑ y∈V, (pencil y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y∈V, 4 := Finset.sum_le_sum (fun y _ => line_bound S cap a y)
    _ = 4*V.card := by simp [Nat.mul_comm]
    _ ≤ 4*(d*(4+2*d)) := Nat.mul_le_mul_left _ vc
    _ = _ := by ring
end Erdos101ProjectiveSecantCap
end
noncomputable section
namespace Erdos101MatchedProjectivity
open EuclideanGeometry MvPolynomial Matrix Erdos101PencilConics Erdos101SecantFrame Erdos101SecantPencils
open scoped Classical Matrix
abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
def lift (p : (EuclideanSpace ℝ (Fin 2))) : Vec := ![p 0,p 1,1]
def row (M : Mat) (i : Fin 3) := affineForm (M i 0) (M i 1) (M i 2)
def forms (M : Mat) := crossForms (row M 0) (row M 1) (row M 2)
lemma eval_row (M : Mat) (w : (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    eval (fun j => w j) (row M i) = (M *ᵥ lift w) i := by
  simp [row,affineForm,mulVec,dotProduct,Fin.sum_univ_three,lift]
def volume (a b c : Vec) :=
  a 0*(b 1*c 2-b 2*c 1)+a 1*(b 2*c 0-b 0*c 2)+a 2*(b 0*c 1-b 1*c 0)
lemma value (M : Mat) (a w : (EuclideanSpace ℝ (Fin 2))) :
    eval (fun i => w i) (conic (forms M) a)=volume (lift a) (lift w) (M *ᵥ lift w) := by
  simp [conic,forms,crossForms,volume,lift,eval_row,smul_eq_C_mul]
lemma nontrivial {M : Mat} {p q : (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (pq : p ≠ q) (nz : r ≠ 0) (image : M *ᵥ lift q=r • lift p) : ∃ i, forms M i ≠ 0 := by
  by_contra! all
  have a := congrArg (eval (fun i => q i)) (all 0)
  have b := congrArg (eval (fun i => q i)) (all 1)
  simp [forms,crossForms,eval_row] at a b
  rw [image] at a b
  simp [lift] at a b
  apply pq
  ext i
  fin_cases i
  · change p 0=q 0
    apply mul_left_cancel₀ nz
    linear_combination b
  · change p 1=q 1
    apply mul_left_cancel₀ nz
    linear_combination -a
lemma line_combination {p a w : (EuclideanSpace ℝ (Fin 2))} (line : w∈line[ℝ,p,a]) :
    ∃ s t : ℝ, lift w=s • lift p+t • lift a := by
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp line
  refine ⟨1-r,r,?_⟩
  rw [← hr]
  funext i
  fin_cases i <;> simp [lift,AffineMap.lineMap_apply_module]
lemma on_conic {M : Mat} {p q a b w : (EuclideanSpace ℝ (Fin 2))} {r s : ℝ}
    (center : M *ᵥ lift q = r • lift p) (anchor : M *ᵥ lift b = s • lift a)
    (first : w∈line[ℝ,p,a]) (second : w∈line[ℝ,q,b]) :
    eval (fun i => w i) (conic (forms M) a)=0 := by
  obtain ⟨i,j,first'⟩ := line_combination first
  obtain ⟨k,l,second'⟩ := line_combination second
  have image : M *ᵥ lift w = k • (r • lift p)+l • (s • lift a) := by
    rw [second',Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,center,anchor]
  rw [value,image,first']
  simp [volume]
  ring
theorem matched_bound (S U : Finset (EuclideanSpace ℝ (Fin 2))) (sub : U ⊆ S) (cap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Poly) (nz : F ≠ 0) {d : ℕ} (degree : F.totalDegree ≤ d) (W : Finset Pair)
    (inside : W ⊆ S ×ˢ S) (many : 4*d < (W.image Prod.fst).card) (M : Mat)
    (anchors : ∀ v∈W, ∃ s : ℝ, M *ᵥ lift v.2=s • lift v.1)
    (partners : ∀ p∈U, ∃ q : (EuclideanSpace ℝ (Fin 2)), p ≠ q ∧ (∃ r : ℝ, r ≠ 0 ∧ M *ᵥ lift q=r • lift p) ∧
      ∀ v∈W, Realized S F (p,q) v) : U.card ≤ 4*d*(4+2*d) := by
  classical
  by_cases populated : U.Nonempty
  · obtain ⟨p₀,h₀⟩ := populated
    obtain ⟨q₀,ne,⟨r,hr,hm⟩,_⟩ := partners p₀ h₀
    have contained : W.image Prod.fst ⊆ S := by
      intro a ha; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_product.mp (inside hv)).1
    apply Erdos101ProjectiveSecantCap.centers_bound S (W.image Prod.fst) U contained sub cap F nz d degree many (forms M)
        (crossForms_degree (affineForm_degree ..) (affineForm_degree ..) (affineForm_degree ..))
        (crossForms_syzygy ..) (nontrivial ne hr hm)
    · intro a ha p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q,_,⟨t,_,pq⟩,hits⟩ := partners p hp
      obtain ⟨_,_,w,ws,wf,wa,_,_,pa,qb,_,_⟩ := hits v hv
      obtain ⟨s,vs⟩ := anchors v hv
      have line : line[ℝ,v.1,w] = line[ℝ,p,v.1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) pa wa.symm
      exact ⟨w,ws,line ▸ left_mem_affineSpan_pair ..,wf,on_conic pq vs pa qb⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp populated]
end Erdos101MatchedProjectivity
end
noncomputable section
namespace Erdos101GenericCenters
open Filter MvPolynomial
open scoped Classical Filter
abbrev Poly := MvPolynomial (Fin 2) ℝ
structure Test where
  start : ℕ
  degree : ℕ
  poly : ℕ → Poly
  nonzero : ∀ n, poly n ≠ 0
  bounded : ∀ n, (poly n).totalDegree ≤ degree
def Test.unit (k : ℕ) : Test := ⟨k,0,fun _ => 1,fun _ => one_ne_zero,fun _ => by simp⟩
def Test.combine (a b : Test) : Test :=
  ⟨max a.start b.start,a.degree+b.degree,fun n => a.poly n*b.poly n,
    fun n => mul_ne_zero (a.nonzero n) (b.nonzero n),
    fun n => (totalDegree_mul ..).trans (Nat.add_le_add (a.bounded n) (b.bounded n))⟩
theorem avoiding_filter {β : Type*} (index : β → ℕ) (point : β → Fin 2 → ℝ)
    (escape : ∀ j : ℕ, ∀ F : Poly, F ≠ 0 → F.totalDegree ≤ j →
      ∃ z : β, index z=j ∧ eval (point z) F ≠ 0) :
    ∃ u : Ultrafilter β, Tendsto index (u : Filter β) atTop ∧
      ∀ (f : ℕ → Poly) (D : ℕ), (∀ j, f j ≠ 0) → (∀ j, (f j).totalDegree ≤ D) →
      ∀ᶠ z in u, eval (point z) (f (index z)) ≠ 0 := by
  let cell (a : Test) : Set β := {z | a.start ≤ index z ∧ eval (point z) (a.poly (index z)) ≠ 0}
  let B : FilterBasis β := {
    sets := Set.range cell
    nonempty := ⟨cell (.unit 0),Set.mem_range_self _⟩
    inter_sets := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      refine ⟨cell (a.combine b),Set.mem_range_self _,?_⟩
      intro z hz
      obtain ⟨large,nz⟩ := hz
      have nz' : eval (point z) (a.poly (index z))*eval (point z) (b.poly (index z)) ≠ 0 := by
        simpa [Test.combine] using nz
      exact ⟨⟨(le_max_left ..).trans large,left_ne_zero_of_mul nz'⟩,
        ⟨(le_max_right ..).trans large,right_ne_zero_of_mul nz'⟩⟩ }
  have : NeBot B.filter := B.hasBasis.neBot_iff.mpr (by
    rintro _ ⟨a,rfl⟩
    let j := max a.start a.degree
    obtain ⟨z,idx,nonzero⟩ := escape j (a.poly j) (a.nonzero j) ((a.bounded j).trans (le_max_right ..))
    exact ⟨z,idx.symm ▸ le_max_left a.start a.degree,by simpa [idx] using nonzero⟩)
  let u := Ultrafilter.of B.filter
  have member (a : Test) : ∀ᶠ z in u, z ∈ cell a := Ultrafilter.of_le B.filter (B.mem_filter_of_mem (Set.mem_range_self a))
  refine ⟨u,tendsto_atTop.mpr (fun j => (member (.unit j)).mono (fun _ h => h.1)),?_⟩
  intro f D nz bd
  exact (member ⟨0,D,f,nz,bd⟩).mono (fun _ h => h.2)
abbrev Limit {β : Type*} (u : Ultrafilter β) := Germ (u : Filter β) ℝ
abbrev Base {β : Type*} (u : Ultrafilter β) (index : β → ℕ) := Limit (u.map index)
def pull {β : Type*} (u : Ultrafilter β) (index : β → ℕ) : Base u index →+* Limit u where
  toFun f := f.compTendsto index (by rw [Ultrafilter.coe_map]; exact tendsto_map)
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)
  map_mul' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)
def position {β : Type*} (u : Ultrafilter β) (point : β → Fin 2 → ℝ) (i : Fin 2) : Limit u :=
  Germ.ofFun (fun z => point z i)
lemma eval_lift {β : Type*} (u : Ultrafilter β) (index : β → ℕ) (point : β → Fin 2 → ℝ)
    (P : MvPolynomial (Fin 2) (ℕ → ℝ)) :
    eval₂Hom (pull u index) (position u point) (map (Germ.coeRingHom (u.map index : Filter ℕ)) P) =
      (Germ.coeRingHom (u : Filter β)) (fun z => eval (point z) (map (Pi.evalRingHom (fun _ : ℕ => ℝ) (index z)) P)) := by
  let L := (eval₂Hom (pull u index) (position u point)).comp (map (Germ.coeRingHom (u.map index : Filter ℕ)))
  let R := (Germ.coeRingHom (u : Filter β)).comp (RingHom.pi (fun z => (eval (point z)).comp
    (map (Pi.evalRingHom (fun _ : ℕ => ℝ) (index z)))))
  have eq : L = R := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change eval₂Hom (pull u index) (position u point)
        (map (Germ.coeRingHom (u.map index : Filter ℕ)) (C c)) =
        (Germ.coeRingHom (u : Filter β)) (fun z => eval (point z)
          (map (Pi.evalRingHom (fun _ : ℕ => ℝ) (index z)) (C c)))
      simp only [MvPolynomial.map_C,eval₂Hom_C,eval_C]
      rfl
    · intro i
      change eval₂Hom (pull u index) (position u point)
        (map (Germ.coeRingHom (u.map index : Filter ℕ)) (X i)) =
        (Germ.coeRingHom (u : Filter β)) (fun z => eval (point z)
          (map (Pi.evalRingHom (fun _ : ℕ => ℝ) (index z)) (X i)))
      simp only [MvPolynomial.map_X,eval₂Hom_X',eval_X]
      rfl
  exact DFunLike.congr_fun eq P
theorem independent_center {β : Type*} (index : β → ℕ) (point : β → Fin 2 → ℝ)
    (escape : ∀ j : ℕ, ∀ F : Poly, F ≠ 0 → F.totalDegree ≤ j →
      ∃ z : β, index z=j ∧ eval (point z) F ≠ 0) :
    ∃ u : Ultrafilter β, Tendsto index (u : Filter β) atTop ∧
      (∀ (f : ℕ → Poly) (D : ℕ), (∀ j, f j ≠ 0) → (∀ j, (f j).totalDegree ≤ D) →
        ∀ᶠ z in u, eval (point z) (f (index z)) ≠ 0) ∧
      let _ : Algebra (Base u index) (Limit u) := (pull u index).toAlgebra
      AlgebraicIndependent (Base u index) (position u point) := by
  classical
  obtain ⟨u,large,avoid⟩ := avoiding_filter index point escape
  refine ⟨u,large,avoid,?_⟩
  let _ : Algebra (Base u index) (Limit u) := (pull u index).toAlgebra
  apply algebraicIndependent_iff.mpr
  intro Q vanishes
  by_contra nz
  let v := u.map index
  let π := Germ.coeRingHom (v : Filter ℕ) (R := ℝ)
  have surj : Function.Surjective π := Quot.mk_surjective
  obtain ⟨P,rep⟩ := MvPolynomial.map_surjective π surj Q
  obtain ⟨m,coeffNz⟩ := exists_coeff_ne_zero nz
  rw [← rep,coeff_map] at coeffNz
  let f (j : ℕ) := map (Pi.evalRingHom (fun _ : ℕ => ℝ) j) P
  have projected : ∀ᶠ j in v, f j ≠ 0 := by
    have someCoeff : ∀ᶠ j in v, (P.coeff m) j ≠ 0 := Ultrafilter.eventually_not.mpr
      (fun hh => coeffNz (Germ.coe_eq.mpr hh))
    filter_upwards [someCoeff] with j hj
    intro zero
    apply hj
    simpa [f,coeff_map] using congrArg (fun Q : MvPolynomial (Fin 2) ℝ => Q.coeff m) zero
  have nzAt : ∀ᶠ z in u, f (index z) ≠ 0 := projected
  let g (j : ℕ) := if f j = 0 then 1 else f j
  have gn (j : ℕ) : g j ≠ 0 := by simp [g]; split_ifs <;> simp_all
  have gd (j : ℕ) : (g j).totalDegree ≤ P.totalDegree := by
    dsimp only [g]
    split_ifs
    · simp
    · exact Finset.sup_mono (support_map_subset _ P)
  have misses : ∀ᶠ z in u, eval (point z) (f (index z)) ≠ 0 := by
    filter_upwards [avoid g P.totalDegree gn gd,nzAt] with z hz hz'
    simpa [g,hz'] using hz
  have must : ∀ᶠ z in u, eval (point z) (f (index z))=0 := by
    apply Germ.coe_eq.mp
    have eq := eval_lift u index point P
    rw [← rep] at vanishes
    exact eq.symm.trans vanishes
  exact (Ultrafilter.eventually_not.mp misses) must
theorem lift_bounded (f : ℕ → Poly) (d : ℕ) (degree : ∀ j, (f j).totalDegree ≤ d) :
    ∃ P : MvPolynomial (Fin 2) (ℕ → ℝ), ∀ j,
      map (Pi.evalRingHom (fun _ : ℕ => ℝ) j) P=f j := by
  classical
  let exponent (v : ℕ × ℕ) := Finsupp.single (0 : Fin 2) v.1 + Finsupp.single 1 v.2
  let B := (Finset.range (d+1) ×ˢ Finset.range (d+1)).image exponent
  have sub (j : ℕ) : (f j).support ⊆ B := by
    intro m hm
    have bound := (le_totalDegree hm).trans (degree j)
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at bound
    apply Finset.mem_image.mpr
    refine ⟨(m 0,m 1),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
    ext i; fin_cases i <;> simp [exponent]
  let P := ∑ m∈B, monomial m (fun j => (f j).coeff m)
  refine ⟨P,fun j => ?_⟩
  change map _ (∑ m∈B, monomial m (fun j => (f j).coeff m))=f j
  rw [map_sum]
  simp only [map_monomial,Pi.evalRingHom_apply]
  conv_rhs => rw [(f j).as_sum]
  symm
  exact Finset.sum_subset (sub j) (fun m _ hm => by
    rw [notMem_support_iff.mp hm]; simp)
theorem transfer_curve {β : Type*} (u : Ultrafilter β) (index : β → ℕ)
    (f : ℕ → Poly) (d : ℕ) (degree : ∀ j, (f j).totalDegree ≤ d) :
    ∃ Q : MvPolynomial (Fin 2) (Base u index), ∀ point : β → Fin 2 → ℝ,
      eval₂Hom (pull u index) (position u point) Q =
        Germ.coeRingHom (u : Filter β) (fun z => eval (point z) (f (index z))) := by
  obtain ⟨P,rep⟩ := lift_bounded f d degree
  refine ⟨map (Germ.coeRingHom (u.map index : Filter ℕ)) P,fun point => ?_⟩
  simpa only [rep] using eval_lift u index point P
end Erdos101GenericCenters
end
noncomputable section
namespace Erdos101FourPencils
open IntermediateField
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
def constants (D : Derivation k K K) : IntermediateField k K := {
  carrier := {x | D x = 0},
  zero_mem' := D.map_zero,
  one_mem' := D.map_one_eq_zero,
  mul_mem' ha hb := by change D (_*_) = 0; rw [D.leibniz,ha,hb,smul_zero,smul_zero,add_zero],
  inv_mem' a ha := by change D a⁻¹ = 0; rw [D.leibniz_inv,ha,smul_zero],
  algebraMap_mem' := D.map_algebraMap, add_mem' ha hb := by change D (_+_) = 0; rw [map_add,ha,hb,add_zero] }
theorem algebraic_constant [CharZero K] (D : Derivation k K K) {a b : K}
    (ha : D a = 0) (hb : IsAlgebraic k⟮a⟯ b) : D b = 0 := by
  let E := k⟮a⟯
  have hE : E ≤ constants D := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr ha)
  let d : Derivation E K K := {
    toLinearMap := {
      toFun := D
      map_add' := D.map_add
      map_smul' := fun z x => by
        change D ((z : K)*x) = (z : K)*D x
        have hz : D (z : K) = 0 := hE z.property
        simp [hz] }
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  have hn := (minpoly.irreducible hb.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval E b)
  have h := d.map_aeval (minpoly E b) b
  rw [minpoly.aeval,map_zero,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hn
lemma radial_identity [CharZero K] (Dx Dy : Derivation k K K) {x y u v : K}
    (hx : Dx x=1) (hy : Dy y=1) (hxy : Dx y=0) (hyx : Dy x=0)
    (hu : Dy u=0) (hv : Dx v=0) (hu0 : u ≠ 0)
    (hs : IsAlgebraic k⟮y/x⟯ (v/u)) : x*Dx u*v = y*Dy v*u := by
  let D := x • Dx + y • Dy
  have ex : D x = x := by simp [D,hx,hyx]
  have ey : D y = y := by simp [D,hy,hxy]
  have eu : D u = x*Dx u := by simp [D,hu]
  have ev : D v = y*Dy v := by simp [D,hv]
  have h0 : D (y/x) = 0 := by rw [D.leibniz_div,ex,ey]; simp [mul_comm]
  have ht := algebraic_constant D h0 hs
  rw [D.leibniz_div,eu,ev] at ht
  have hz := (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (inv_ne_zero hu0))
  linear_combination -hz
def ratio (a b : K) := ((b-1)*a)/(b*(a-1))
lemma derivative_of_ratio (D : Derivation k K K) (x u c : K)
    (hx : D x=1) (hc : D c=0) (he : c*(u*(x-1))=(u-1)*x) :
    x^2*D u=c*u^2 := by
  have hd := congrArg D he
  simp only [D.leibniz,map_sub,D.map_one_eq_zero,hx,hc,smul_eq_mul] at hd
  linear_combination (x*D u+u)*he-x*u*hd

end Erdos101FourPencils
end
end
end
