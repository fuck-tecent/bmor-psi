import Mathlib
import Conjectures.Erdos.P837.SeedIntervalFromSparseP1
import Conjectures.Erdos.P837.SeedIntervalFromSparseP2

section
namespace ProofMesh.Node_p837_seed_interval_from_sparse_v1
private abbrev proofMeshFrozenType : Prop :=
  (
    (
    ∀ (V : Type) [Fintype V] [DecidableEq V],
        (10:ℝ)^8 ≤ Real.log (Fintype.card V:ℝ) →
        ∃ Q : Finset (Finset V),
          (∀ e ∈ Q, e.card = 3) ∧
          (∀ q : Finset V, q.card = 2 → (Q.filter (fun e => q ⊆ e)).card ≤ 2) ∧
          Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
          (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
            (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
          (∀ S : Finset V, 200 < S.card →
            (S.card:ℝ) ≤ (Fintype.card V:ℝ)/
              (100 * (Real.exp 2000 * (Real.log (Fintype.card V:ℝ))^2)) →
            ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13)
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
    Set.Icc (4/9:ℝ) (4/9 + Real.exp (-1000000000)) ⊆ S
    )
  )
section ProofMeshHelpers
open scoped Topology BigOperators
open Filter
section PMCombined41
open scoped BigOperators
namespace P837Pairs

def ltPairs (K : Finset ℕ) := (K ×ˢ K).filter (fun p => p.1 < p.2)

theorem two_sum_pair (K : Finset ℕ) (w : ℕ → ℝ) :
    2 * (∑ p ∈ ltPairs K, w p.1 * w p.2) =
      (∑ i ∈ K, w i)^2 - ∑ i ∈ K, w i ^ 2 := by
  classical
  let L := ltPairs K
  let R := (K ×ˢ K).filter (fun p => p.2 < p.1)
  let D := (K ×ˢ K).filter (fun p => p.1 = p.2)
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hL hR
    exact lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hLRD : Disjoint (L ∪ R) D := by
    rw [Finset.disjoint_left]
    intro p hU hD
    rcases Finset.mem_union.mp hU with hL|hR
    · exact (ne_of_lt (Finset.mem_filter.mp hL).2) (Finset.mem_filter.mp hD).2
    · exact (ne_of_gt (Finset.mem_filter.mp hR).2) (Finset.mem_filter.mp hD).2
  have hu : K ×ˢ K = (L ∪ R) ∪ D := by
    ext p
    simp [L,R,D,ltPairs]
    have hr := lt_trichotomy p.1 p.2
    tauto
  have hr : (∑ p ∈ R, w p.1*w p.2) = ∑ p ∈ L, w p.1*w p.2 := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp [R] at hp
      simp [L,ltPairs,hp.1.1,hp.1.2,hp.2]
    · intro a ha b hb hab
      simpa using congrArg Prod.swap hab
    · intro p hp
      refine ⟨p.swap,?_,by simp⟩
      simp [L,ltPairs] at hp
      simp [R,hp.1.1,hp.1.2,hp.2]
    · intro p hp
      exact mul_comm _ _
  have hd : (∑ p ∈ D, w p.1*w p.2) = ∑ i ∈ K, w i^2 := by
    symm
    refine Finset.sum_bij (fun i _ => (i,i)) ?_ ?_ ?_ ?_
    · intro i hi
      simp [D,hi]
    · intro a ha b hb hab
      exact congrArg Prod.fst hab
    · intro p hp
      simp [D] at hp
      exact ⟨p.1,hp.1.1,Prod.ext rfl hp.2⟩
    · intro i hi
      exact pow_two _
  have h : (∑ i ∈ K, w i)^2 = (∑ p ∈ L, w p.1*w p.2) +
      (∑ p ∈ L, w p.1*w p.2) + ∑ i ∈ K, w i^2 := by
    rw [pow_two,Finset.sum_mul_sum,← Finset.sum_product K K (fun p : ℕ × ℕ => w p.1 * w p.2),hu,Finset.sum_union hLRD,
      Finset.sum_union hLR,hr,hd]
  change 2 * (∑ p ∈ L, w p.1*w p.2) = _
  linarith

theorem pair_upper (K : Finset ℕ) (hK : 0 < K.card) (w : ℕ → ℝ) :
    2 * ∑ p ∈ ltPairs K, w p.1*w p.2 ≤
      (1 - (K.card : ℝ)⁻¹) * (∑ i ∈ K, w i)^2 := by
  have hpos : (0 : ℝ) < K.card := by exact_mod_cast hK
  have hC := Finset.sum_mul_sq_le_sq_mul_sq K w (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,Nat.cast_one] at hC
  rw [two_sum_pair]
  have hD : (∑ i ∈ K, w i)^2 / (K.card : ℝ) ≤ ∑ i ∈ K, w i^2 :=
    (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hC)
  rw [sub_mul,one_mul,inv_mul_eq_div]
  linarith

end P837Pairs
namespace P837Link

noncomputable def poly (x t b : ℝ) : ℝ := 3*t*(1-b)*b^2 + x*b^3

noncomputable def theta (x t : ℝ) : ℝ := 4*t^3/(3*t-x)^2

theorem factor (x t b : ℝ) (hd : 3*t-x ≠ 0) :
    theta x t - poly x t b =
      (3*t-x)*(b-2*t/(3*t-x))^2*(b+t/(3*t-x)) := by
  unfold theta poly
  set d := 3*t-x with hdd
  have hdn : d ≠ 0 := hd
  have hx : x = 3*t-d := by linarith
  rw [hx]
  field_simp [hdn]
  ring

theorem max_eq {x t : ℝ} (ht : 0 < t) (hx : x ≤ t) :
    (∀ b ∈ Set.Icc (0 : ℝ) 1, poly x t b ≤ theta x t) ∧
    ∃ b ∈ Set.Icc (0 : ℝ) 1, poly x t b = theta x t := by
  have hd : 0 < 3*t-x := by linarith
  constructor
  · intro b hb
    apply sub_nonneg.mp
    rw [factor _ _ _ hd.ne']
    exact mul_nonneg (mul_nonneg hd.le (sq_nonneg _))
      (add_nonneg hb.1 (div_nonneg ht.le hd.le))
  · refine ⟨2*t/(3*t-x),⟨div_nonneg (by positivity) hd.le, (div_le_one hd).2 (by linarith)⟩,?_⟩
    have h := factor x t (2*t/(3*t-x)) hd.ne'
    simp only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_mul] at h
    exact (sub_eq_zero.mp h).symm

theorem max_eq_of_ge {x t : ℝ} (ht : 0 ≤ t) (hx : t ≤ x) :
    (∀ b ∈ Set.Icc (0 : ℝ) 1, poly x t b ≤ x) ∧
    ∃ b ∈ Set.Icc (0 : ℝ) 1, poly x t b = x := by
  constructor
  · intro b hb
    apply sub_nonneg.mp
    calc
      x - poly x t b = (1-b)*(x*(1+b-2*b^2)+3*(x-t)*b^2) := by unfold poly; ring
      _ = (1-b)*(x*(1-b)*(1+2*b)+3*(x-t)*b^2) := by ring
      _ ≥ 0 := by
        have := hb.1
        have := sub_nonneg.mpr hb.2
        have := sub_nonneg.mpr hx
        have := ht.trans hx
        positivity
  · exact ⟨1,⟨by norm_num,le_rfl⟩,by simp [poly]⟩

theorem theta_sub (x t : ℝ) (hd : 3*t-x ≠ 0) :
    theta x t - x = (t-x)^2*(4*t-x)/(3*t-x)^2 := by
  unfold theta
  set d := 3*t-x with hdd
  have hdn : d ≠ 0 := hd
  have hx : x = 3*t-d := by linarith
  rw [hx]
  field_simp [hdn]
  ring

theorem theta_strict {x t : ℝ} (ht : 0 < t) (hx : x < t) :
    x < theta x t := by
  apply sub_pos.mp
  rw [theta_sub _ _ (by linarith)]
  have hd : 0 < 3*t-x := by linarith
  have h4 : 0 < 4*t-x := by linarith
  have h1 : 0 < t-x := sub_pos.mpr hx
  positivity

theorem exact_seeds :
    theta (4/9) (1/2) = 162/361 ∧ theta (4/9) (2/3) = 24/49 ∧
    theta (4/9) 1 = 324/529 := by norm_num [theta]

theorem extend_interval {C : Set ℝ} {a b e : ℝ} {f : ℝ → ℝ}
    (ha : a ≤ b) (hbe : b ≤ e)
    (hbase : Set.Icc a b ⊆ C)
    (hleft : ∀ x, (∀ ε > (0 : ℝ), ∃ y ∈ C, x - ε < y ∧ y ≤ x) → x ∈ C)
    (hcont : ContinuousOn f (Set.Icc a e))
    (hs : ∀ x ∈ Set.Icc a e, x ∈ C → f x ∈ C)
    (hup : ∀ x ∈ Set.Icc a e, f x ≤ e)
    (hgt : ∀ x ∈ Set.Ico a e, x < f x)
    (hf : f a ≤ b) : Set.Icc a e ⊆ C := by
  let D := {x | x ∈ Set.Icc b e ∧ Set.Icc a x ⊆ C}
  have hb : b ∈ D := ⟨⟨le_rfl,hbe⟩,hbase⟩
  have hne : D.Nonempty := ⟨b,hb⟩
  have hbd : BddAbove D := ⟨e,fun x hx => hx.1.2⟩
  let u := sSup D
  have hbu : b ≤ u := le_csSup hbd hb
  have hue : u ≤ e := csSup_le hne (fun x hx => hx.1.2)
  have hre : ∀ x, a ≤ x → x < u → x ∈ C := by
    intro x hx hxu
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hne hxu
    exact hy.2 ⟨hx,hxy.le⟩
  have hu : u ∈ C := by
    apply hleft
    intro ε hε
    by_cases h : u ≤ a
    · have heu : u = a := le_antisymm h (ha.trans hbu)
      exact ⟨a,hbase ⟨le_rfl,ha⟩,by linarith, by linarith⟩
    · have hv : (max a (u-ε/2)) < u := max_lt (lt_of_not_ge h) (by linarith)
      refine ⟨_,hre _ (le_max_left _ _) hv,?_,hv.le⟩
      linarith [le_max_right a (u-ε/2)]
  have hi : Set.Icc a u ⊆ C := by
    intro x hx
    rcases hx.2.lt_or_eq with hl|he
    · exact hre x hx.1 hl
    · simpa [he] using hu
  by_cases h : e ≤ u
  · intro x hx
    exact hi ⟨hx.1,hx.2.trans h⟩
  have hfu : u < f u := hgt u ⟨ha.trans hbu,lt_of_not_ge h⟩
  have hfe : f u ≤ e := hup u ⟨ha.trans hbu,hue⟩
  have hfd : f u ∈ D := by
    refine ⟨⟨hbu.trans hfu.le,hfe⟩,?_⟩
    intro x hx
    by_cases hxU : x ≤ u
    · exact hi ⟨hx.1,hxU⟩
    have hIVT := intermediate_value_Icc (ha.trans hbu) (hcont.mono (Set.Icc_subset_Icc_right hue))
    obtain ⟨z,hz,rfl⟩ := hIVT ⟨hf.trans (hbu.trans (le_of_lt (lt_of_not_ge hxU))),hx.2⟩
    exact hs z ⟨hz.1,hz.2.trans hue⟩ (hi hz)
  exact False.elim ((not_lt_of_ge (le_csSup hbd hfd)) hfu)

theorem theta_le {x t : ℝ} (ht : 0 < t) (hx : x ≤ t) :
    theta x t ≤ t := by
  have hd : 0 < 3*t-x := by linarith
  have hp : 2*t ≤ 3*t-x := by linarith
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) hp 2
  unfold theta
  apply (div_le_iff₀ (sq_pos_of_pos hd)).2
  nlinarith [mul_le_mul_of_nonneg_right hs ht.le]

theorem theta_continuousOn {a t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x => theta x t) (Set.Icc a t) := by
  unfold theta
  apply continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
  intro x hx
  change (3*t-x)^2 ≠ 0
  exact pow_ne_zero 2 (by linarith [hx.2])

theorem extend_three_links {C : Set ℝ}
    (hbase : Set.Icc (4/9 : ℝ) (162/361) ⊆ C)
    (hleft : ∀ x, (∀ ε > (0 : ℝ), ∃ y ∈ C, x - ε < y ∧ y ≤ x) → x ∈ C)
    (hs : ∀ t ∈ ({(1/2 : ℝ), 2/3, 1} : Finset ℝ), ∀ x ∈ Set.Icc (4/9) t,
      x ∈ C → theta x t ∈ C) :
    Set.Icc (4/9 : ℝ) 1 ⊆ C := by
  classical
  have step (b t : ℝ) (hab : 4/9 ≤ b) (hbt : b ≤ t) (ht : 0 < t)
      (hts : t ∈ ({(1/2 : ℝ),2/3,1} : Finset ℝ))
      (hseed : theta (4/9) t ≤ b)
      (hi : Set.Icc (4/9 : ℝ) b ⊆ C) : Set.Icc (4/9 : ℝ) t ⊆ C :=
    extend_interval hab hbt hi hleft (theta_continuousOn ht) (hs t hts)
      (fun _ hx => theta_le ht hx.2) (fun _ hx => theta_strict ht hx.2) hseed
  have h1 := step (162/361) (1/2) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by rw [exact_seeds.1]) hbase
  have h2 := step (1/2) (2/3) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by rw [exact_seeds.2.1]; norm_num) h1
  exact step (2/3) 1 (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by rw [exact_seeds.2.2]; norm_num) h2

end P837Link
open scoped BigOperators
open Filter
namespace P837Star
open P837Pairs P837Glue P837Link P837Range

def leaves (m : ℕ) : Finset ℕ := Finset.Icc 1 m

def colors (m : ℕ) : Finset ℕ := insert 0 (leaves m)

def star (m : ℕ) : Finset (ℕ × ℕ × ℕ) := ({0} : Finset ℕ) ×ˢ ltPairs (leaves m)

theorem card_leaves (m : ℕ) : (leaves m).card = m := by simp [leaves, Nat.card_Icc]

theorem valid (m : ℕ) : Valid (colors m) (star m) := by
  intro p hp
  have hh := Finset.mem_product.mp hp
  have h0 : p.1 = 0 := Finset.mem_singleton.mp hh.1
  have hh₂ := Finset.mem_filter.mp hh.2
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hh₂.1
  have hlt := hh₂.2
  have hi₁ : 1 ≤ p.2.1 := (Finset.mem_Icc.mp hi).1
  exact ⟨by omega,hlt,by simp [colors,h0],by simp [colors,hi],by simp [colors,hj]⟩

theorem star_value (m : ℕ) (w : ℕ → ℝ) :
    cubic (star m) w = 6*w 0*(∑ p ∈ ltPairs (leaves m),w p.1*w p.2) := by
  unfold cubic star
  rw [Finset.sum_product]
  simp [Finset.mul_sum, mul_assoc]

noncomputable def level (m : ℕ) : ℝ := (4/9)*(1-(m:ℝ)⁻¹)

theorem star_bound (m : ℕ) (hm : 0 < m) {w : ℕ → ℝ} (hw : Weights (colors m) w) :
    cubic (star m) w ≤ level m := by
  let b := ∑ i ∈ leaves m, w i
  have ha0 : 0 ≤ w 0 := hw.1 0 (Finset.mem_insert_self _ _)
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun i hi => hw.1 i (Finset.mem_insert_of_mem hi))
  have hz : 0 ∉ leaves m := by simp [leaves]
  have hmass := hw.2
  rw [show colors m = insert 0 (leaves m) from rfl,Finset.sum_insert hz] at hmass
  change w 0 + b = 1 at hmass
  have ht : 0 ≤ (1-(m:ℝ)⁻¹ : ℝ) := by
    have hmr : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hmr)
  have hp := pair_upper (leaves m) (by rw [card_leaves]; exact hm) w
  rw [card_leaves] at hp
  change 2 * ∑ p ∈ ltPairs (leaves m), w p.1*w p.2 ≤ (1-(m:ℝ)⁻¹)*b^2 at hp
  have hk : 0 ≤ 3 * w 0 := by positivity
  have hb1 : b ≤ 1 := by linarith
  have hpoly : 3*(1-b)*b^2 ≤ 4/9 := by
    have hh : (3*b-2)^2*(3*b+1) ≥ 0 := by positivity
    nlinarith
  have hscale := mul_le_mul_of_nonneg_left hpoly ht
  rw [star_value]
  unfold level
  have hpair := mul_le_mul_of_nonneg_left hp hk
  have he : w 0 = 1-b := by linarith
  rw [he] at hpair ⊢
  nlinarith

theorem star_attains (m : ℕ) (hm : 0 < m) :
    ∃ w, Weights (colors m) w ∧ cubic (star m) w = level m := by
  let w : ℕ → ℝ := fun i => if i = 0 then 1/3 else (2/3)/(m:ℝ)
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hz : 0 ∉ leaves m := by simp [leaves]
  have hc (i : ℕ) (hi : i ∈ leaves m) : w i = (2/3)/(m:ℝ) := by
    have hne : i ≠ 0 := fun h => hz (h ▸ hi)
    simp [w,hne]
  have hb : (∑ i ∈ leaves m, w i) = 2/3 := by
    rw [Finset.sum_congr rfl hc,Finset.sum_const,card_leaves,nsmul_eq_mul]
    field_simp
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro i _
    dsimp [w]
    split <;> positivity
  · rw [show colors m = insert 0 (leaves m) from rfl,Finset.sum_insert hz,hb]
    norm_num [w]
  · have hs : (∑ i ∈ leaves m, w i^2) = (4/9)/(m:ℝ) := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [hc i hi]),Finset.sum_const,card_leaves,nsmul_eq_mul]
      field_simp
      ring
    have hp := two_sum_pair (leaves m) w
    rw [hb,hs] at hp
    rw [star_value]
    have hw0 : w 0 = 1/3 := by simp [w]
    rw [hw0]
    unfold level
    rw [show (6 : ℝ) * (1/3) = 2 by norm_num, hp]
    field_simp <;> ring

theorem star_mem_spectrum (m : ℕ) (hm : 0 < m) : level m ∈ Spectrum := by
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  refine ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hmr)),?_⟩
  intro ε hε
  obtain ⟨w,hw,hval⟩ := star_attains m hm
  exact ⟨colors m,star m,w,valid m,hw,by linarith,fun _ hu => star_bound m hm hu⟩

theorem four_ninths_mem_spectrum : (4/9 : ℝ) ∈ Spectrum := by
  apply spectrum_closed_from_below
  intro ε hε
  have hz : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto level atTop (𝓝 (4/9 : ℝ)) := by
    unfold level
    simpa using (tendsto_const_nhds (x := (4/9 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hz)
  obtain ⟨m,hm,hv⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually_const_lt (show (4/9:ℝ)-ε < 4/9 by linarith))).exists
  refine ⟨level m,star_mem_spectrum m (by omega),hv,?_⟩
  unfold level
  have h1 : 0 ≤ (m:ℝ)⁻¹ := by positivity
  nlinarith

end P837Star
open scoped BigOperators
namespace P837Product
open P837Range P837Glue P837Pairs

def code (k i j : ℕ) := i*k+j+1

theorem code_tag {k i j : ℕ} (hj : j < k) : (code k i j-1) % k = j := by
  simp [code,Nat.add_mod,Nat.mod_eq_of_lt hj]

theorem code_row {k i j : ℕ} (hk : 0 < k) (hj : j < k) :
    (code k i j-1)/k = i := by
  rw [show code k i j-1 = j+k*i by simp [code,Nat.add_comm,Nat.mul_comm]]
  rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hj, zero_add]

theorem code_order {k i i' j j' : ℕ} (hi : i < i') (hj : j < k) :
    code k i j < code k i' j' := by
  have h := Nat.mul_le_mul_right k (show i+1 ≤ i' by omega)
  rw [Nat.add_mul,one_mul] at h
  unfold code
  omega

def grid (k : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (R ×ˢ Finset.range k).image (fun p => code k p.1 p.2)

def gridTriples (k : ℕ) (T : Finset (ℕ × ℕ × ℕ)) :
    Finset (ℕ × ℕ × ℕ) :=
  (T ×ˢ (Finset.range k ×ˢ (Finset.range k ×ˢ Finset.range k))).image
    (fun p => (code k p.1.1 p.2.1,code k p.1.2.1 p.2.2.1,code k p.1.2.2 p.2.2.2))

def apexEdges (k : ℕ) (R : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ltPairs (Finset.range k) ×ˢ (R ×ˢ R)).image
    (fun p => (0,min (code k p.2.1 p.1.1) (code k p.2.2 p.1.2),
                 max (code k p.2.1 p.1.1) (code k p.2.2 p.1.2)))

theorem no_zero_grid (k : ℕ) (R : Finset ℕ) : 0 ∉ grid k R := by
  intro h
  obtain ⟨⟨i,j⟩,_,hh⟩ := Finset.mem_image.mp h
  simp [code] at hh

theorem valid_grid {k : ℕ} {T : Finset (ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hT : Valid R T) : Valid (insert 0 (grid k R)) (gridTriples k T) := by
  intro p hp
  obtain ⟨⟨⟨i,j,l⟩,u,v,w⟩,hm,rfl⟩ := Finset.mem_image.mp hp
  simp only [Finset.mem_product, Finset.mem_range] at hm
  obtain ⟨hij,hjl,hi,hj,hl⟩ := hT _ hm.1
  refine ⟨code_order hij hm.2.1, code_order hjl hm.2.2.1,?_,?_,?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,u),by simp [hi,hm.2.1],rfl⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(j,v),by simp [hj,hm.2.2.1],rfl⟩)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(l,w),by simp [hl,hm.2.2.2],rfl⟩)

theorem code_mem_grid {k : ℕ} {R : Finset ℕ} {i j : ℕ}
    (hi : i ∈ R) (hj : j < k) : code k i j ∈ grid k R :=
  Finset.mem_image.mpr ⟨(i,j),by simp [hi,hj],rfl⟩

theorem valid_apex {k : ℕ} {R : Finset ℕ} :
    Valid (insert 0 (grid k R)) (apexEdges k R) := by
  intro p hp
  obtain ⟨⟨⟨j,j'⟩,i,i'⟩,hm,rfl⟩ := Finset.mem_image.mp hp
  simp only [Finset.mem_product,ltPairs,Finset.mem_filter,Finset.mem_range] at hm
  obtain ⟨⟨⟨hj,hj'⟩,hjj⟩,hi,hi'⟩ := hm
  have he : code k i j ≠ code k i' j' := by
    intro heq
    have h := congrArg (fun x : ℕ => (x-1) % k) heq
    change (code k i j-1) % k = (code k i' j'-1) % k at h
    rw [code_tag hj,code_tag hj'] at h
    omega
  have h1 : code k i j ∈ grid k R := code_mem_grid hi hj
  have h2 : code k i' j' ∈ grid k R := code_mem_grid hi' hj'
  rcases lt_or_gt_of_ne he with h | h
  · simp only [min_eq_left h.le,max_eq_right h.le]
    exact ⟨by simp [code],h,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem h1,Finset.mem_insert_of_mem h2⟩
  · simp only [min_eq_right h.le,max_eq_left h.le]
    exact ⟨by simp [code],h,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem h2,Finset.mem_insert_of_mem h1⟩

theorem disjoint_edges (k : ℕ) (T : Finset (ℕ × ℕ × ℕ)) (R : Finset ℕ) :
    Disjoint (gridTriples k T) (apexEdges k R) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨⟨⟨i,j,l⟩,u,v,w⟩,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hq
  have h := congrArg Prod.fst hq
  simp [code] at h

def edges (k : ℕ) (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) :=
  gridTriples k T ∪ apexEdges k R

theorem valid_edges {k : ℕ} {T : Finset (ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hT : Valid R T) : Valid (insert 0 (grid k R)) (edges k R T) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp|hp
  · exact valid_grid hT p hp
  · exact valid_apex p hp

theorem code_inj {k i j i' j' : ℕ} (hj : j < k) (hj' : j' < k)
    (h : code k i j = code k i' j') : i = i' ∧ j = j' := by
  have hk : 0 < k := Nat.zero_lt_of_lt hj
  refine ⟨?_,?_⟩
  · have h' := congrArg (fun x : ℕ => (x-1)/k) h
    change (code k i j-1)/k = (code k i' j'-1)/k at h'
    rwa [code_row hk hj,code_row hk hj'] at h'
  · have h' := congrArg (fun x : ℕ => (x-1) % k) h
    change (code k i j-1) % k = (code k i' j'-1) % k at h'
    rwa [code_tag hj,code_tag hj'] at h'

noncomputable def rowMass (k : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range k, w (code k i j)

noncomputable def tagMass (k : ℕ) (R : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ R, w (code k i j)

theorem grid_cubic (k : ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ→ℝ) :
    cubic (gridTriples k T) w = cubic T (rowMass k w) := by
  unfold cubic gridTriples
  rw [Finset.sum_image]
  · congr 1
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.sum_product]
    unfold rowMass
    calc
      _ = ∑ a ∈ Finset.range k, w (code k p.1 a) *
          ((∑ b ∈ Finset.range k,w (code k p.2.1 b)) *
            (∑ c ∈ Finset.range k,w (code k p.2.2 c))) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_mul (Finset.range k) (fun b => w (code k p.2.1 b))
          (∑ c ∈ Finset.range k, w (code k p.2.2 c))]
        rw [Finset.mul_sum (Finset.range k)
          (fun b => w (code k p.2.1 b) * ∑ c ∈ Finset.range k, w (code k p.2.2 c))
          (w (code k p.1 a))]
        apply Finset.sum_congr rfl
        intro b hb
        simp only [Finset.mul_sum]
      _ = _ := (Finset.sum_mul _ (fun a => w (code k p.1 a)) _).symm
  · intro p hp q hq h
    obtain ⟨⟨i,j,l⟩,a,b,c⟩ := p
    obtain ⟨⟨i',j',l'⟩,a',b',c'⟩ := q
    simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at hp hq
    obtain ⟨hi,ha⟩ := code_inj hp.2.1 hq.2.1 (congrArg Prod.fst h)
    obtain ⟨hj,hb⟩ := code_inj hp.2.2.1 hq.2.2.1 (congrArg (fun p => p.2.1) h)
    obtain ⟨hl,hc⟩ := code_inj hp.2.2.2 hq.2.2.2 (congrArg (fun p => p.2.2) h)
    change i = i' at hi
    change j = j' at hj
    change l = l' at hl
    simp [hi,hj,hl,ha,hb,hc]

theorem sort_code_inj {k i i' j j' u u' v v' : ℕ}
    (hj : j < k) (hj' : j' < k) (hv : v < k) (hv' : v' < k)
    (hjj : j < j') (hvv : v < v')
    (h : (min (code k i j) (code k i' j'),max (code k i j) (code k i' j')) =
          (min (code k u v) (code k u' v'),max (code k u v) (code k u' v'))) :
    i=u ∧ i'=u' ∧ j=v ∧ j'=v' := by
  let a := code k i j
  let b := code k i' j'
  let c := code k u v
  let d := code k u' v'
  change (min a b,max a b) = (min c d,max c d) at h
  have hn : a = c ∧ b = d ∨ a = d ∧ b = c := by
    rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd
    · exact Or.inl (by simpa [min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd] using h)
    · exact Or.inr (by simpa [min_eq_left hab,max_eq_right hab,min_eq_right hcd,max_eq_left hcd] using h)
    · exact Or.inr ((by simpa [min_eq_right hab,max_eq_left hab,min_eq_left hcd,max_eq_right hcd] using h : b=c ∧ a=d).symm)
    · exact Or.inl ((by simpa [min_eq_right hab,max_eq_left hab,min_eq_right hcd,max_eq_left hcd] using h : b=d ∧ a=c).symm)
  rcases hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain ⟨h₁a,h₁b⟩ := code_inj hj hv h₁
    obtain ⟨h₂a,h₂b⟩ := code_inj hj' hv' h₂
    exact ⟨h₁a,h₂a,h₁b,h₂b⟩
  · have h₁b := (code_inj hj hv' h₁).2
    have h₂b := (code_inj hj' hv h₂).2
    omega

theorem apex_cubic (k : ℕ) (R : Finset ℕ) (w : ℕ→ℝ) :
    cubic (apexEdges k R) w =
      6*w 0*(∑ p ∈ ltPairs (Finset.range k), tagMass k R w p.1 * tagMass k R w p.2) := by
  unfold cubic apexEdges
  rw [Finset.sum_image]
  · rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p hp
    unfold tagMass
    rw [Finset.sum_mul_sum,← Finset.sum_product R R
      (fun q => w (code k q.1 p.1)*w (code k q.2 p.2)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rcases le_total (code k q.1 p.1) (code k q.2 p.2) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,mul_comm (w (code k q.1 p.1)) (w (code k q.2 p.2))]
  · intro p hp q hq h
    obtain ⟨⟨j,j'⟩,i,i'⟩ := p
    obtain ⟨⟨v,v'⟩,u,u'⟩ := q
    simp only [Finset.mem_coe,Finset.mem_product,ltPairs,Finset.mem_filter,Finset.mem_range] at hp hq
    obtain ⟨hi,hi',hj,hj'⟩ := sort_code_inj hp.1.1.1 hp.1.1.2 hq.1.1.1 hq.1.1.2
      hp.1.2 hq.1.2 (congrArg Prod.snd h)
    change i = u at hi
    change i' = u' at hi'
    simp [hi,hi',hj,hj']

theorem edge_cubic (k : ℕ) (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ→ℝ) :
    cubic (edges k R T) w = cubic T (rowMass k w) +
      6*w 0*(∑ p ∈ ltPairs (Finset.range k),tagMass k R w p.1 * tagMass k R w p.2) := by
  rw [← grid_cubic, ← apex_cubic]
  unfold cubic edges
  rw [Finset.sum_union (disjoint_edges k T R),mul_add]

open P837Link

theorem mass_grid_row {k : ℕ} (R : Finset ℕ) (w : ℕ→ℝ) :
    (∑ i ∈ grid k R,w i) = ∑ i ∈ R,rowMass k w i := by
  unfold grid rowMass
  rw [Finset.sum_image,Finset.sum_product]
  intro p hp q hq h
  simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at hp hq
  obtain ⟨h1,h2⟩ := code_inj hp.2 hq.2 h
  exact Prod.ext h1 h2

theorem col_eq_row (k : ℕ) (R : Finset ℕ) (w : ℕ→ℝ) :
    (∑ j ∈ Finset.range k,tagMass k R w j) = (∑ i ∈ R,rowMass k w i) := by
  unfold tagMass rowMass
  rw [Finset.sum_comm]

theorem cubic_scale (T : Finset (ℕ × ℕ × ℕ)) (b : ℝ) (w : ℕ→ℝ) :
    cubic T (fun i => b*w i) = b^3 * cubic T w := by
  unfold cubic
  rw [← mul_assoc, mul_comm (b^3) 6,mul_assoc]
  apply congrArg ((6 : ℝ) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem cubic_congr (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T)
    {w u : ℕ→ℝ} (h : ∀ i ∈ R,w i = u i) : cubic T w = cubic T u := by
  unfold cubic
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨_,_,h1,h2,h3⟩ := hT _ hp
  rw [h _ h1,h _ h2,h _ h3]

theorem cubic_le_mass (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T)
    {w : ℕ→ℝ} (hw : ∀ i ∈ R,0 ≤ w i) {x : ℝ}
    (hx : ∀ u,Weights R u → cubic T u ≤ x) :
    cubic T w ≤ x*(∑ i ∈ R,w i)^3 := by
  let b := ∑ i ∈ R,w i
  have hb : 0 ≤ b := Finset.sum_nonneg hw
  change cubic T w ≤ x*b^3
  rcases hb.eq_or_lt with hb0|hb0
  · have hi (i : ℕ) (hi : i ∈ R) : w i = 0 := by
      apply le_antisymm _ (hw i hi)
      have hn : w i ≤ b := Finset.single_le_sum (f:=w) hw hi
      linarith
    rw [cubic_congr R T hT (u:=fun _ => 0) hi]
    simp [cubic,← hb0]
  · let u : ℕ → ℝ := fun i => w i / b
    have hu : Weights R u := by
      refine ⟨fun i hi => div_nonneg (hw i hi) hb,?_⟩
      dsimp [u]
      rw [← Finset.sum_div]
      exact div_self hb0.ne'
    have he : w = fun i => b*u i := by funext i; simp [u,mul_div_cancel₀,hb0.ne']
    calc
      cubic T w = b^3 * cubic T u := by rw [← cubic_scale,← he]
      _ ≤ x*b^3 := by rw [mul_comm x]; exact mul_le_mul_of_nonneg_left (hx u hu) (by positivity)

theorem linked_upper {k : ℕ} (hk : 0 < k) {T : Finset (ℕ × ℕ × ℕ)} {R : Finset ℕ}
    (hT : Valid R T) {x : ℝ} (hbound : ∀ u,Weights R u → cubic T u ≤ x)
    {w : ℕ→ℝ} (hw : Weights (insert 0 (grid k R)) w) :
    cubic (edges k R T) w ≤ poly x (1-(k:ℝ)⁻¹) (∑ i ∈ R,rowMass k w i) := by
  let b := ∑ i ∈ R,rowMass k w i
  have hw0 := hw.1 0 (Finset.mem_insert_self _ _)
  have hm := hw.2
  rw [Finset.sum_insert (no_zero_grid k R),mass_grid_row] at hm
  change w 0 + b = 1 at hm
  have hrows (i : ℕ) (hi : i ∈ R) : 0 ≤ rowMass k w i := by
    exact Finset.sum_nonneg (fun j hj => hw.1 _ (Finset.mem_insert_of_mem (code_mem_grid hi (Finset.mem_range.mp hj))))
  have hrow := cubic_le_mass R T hT hrows hbound
  have hpair := pair_upper (Finset.range k) (by simpa using hk) (tagMass k R w)
  rw [Finset.card_range,col_eq_row] at hpair
  change 2 * (∑ p ∈ ltPairs (Finset.range k), tagMass k R w p.1*tagMass k R w p.2) ≤
    (1-(k:ℝ)⁻¹)*b^2 at hpair
  have hscaled := mul_le_mul_of_nonneg_left hpair (show 0 ≤ 3*w 0 by positivity)
  rw [edge_cubic]
  unfold poly
  have hxw : w 0 = 1-b := by linarith
  rw [hxw] at hscaled ⊢
  change cubic T (rowMass k w) ≤ x*b^3 at hrow
  linarith

noncomputable def testWeight (k : ℕ) (w : ℕ→ℝ) (b : ℝ) (i : ℕ) :=
  if i = 0 then 1-b else b*w ((i-1)/k)/(k:ℝ)

theorem test_on_code {k i j : ℕ} (hk : 0 < k) (hj : j < k) (w : ℕ→ℝ) (b : ℝ) :
    testWeight k w b (code k i j) = b*w i/(k:ℝ) := by
  unfold testWeight
  rw [if_neg (by simp [code]),code_row hk hj]

theorem row_test {k : ℕ} (hk : 0 < k) (w : ℕ→ℝ) (b : ℝ) (i : ℕ) :
    rowMass k (testWeight k w b) i = b*w i := by
  unfold rowMass
  rw [Finset.sum_congr rfl (fun j hj => test_on_code hk (Finset.mem_range.mp hj) w b),
    Finset.sum_const, Finset.card_range,nsmul_eq_mul]
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  field_simp

theorem tag_test {k : ℕ} (hk : 0 < k) {R : Finset ℕ} {w : ℕ→ℝ}
    (hw : Weights R w) (b : ℝ) {j : ℕ} (hj : j < k) :
    tagMass k R (testWeight k w b) j = b/(k:ℝ) := by
  unfold tagMass
  rw [Finset.sum_congr rfl (fun i _ => test_on_code hk hj w b),← Finset.sum_div,
    ← Finset.mul_sum,hw.2,mul_one]

theorem test_feasible {k : ℕ} (hk : 0 < k) {R : Finset ℕ} {w : ℕ→ℝ}
    (hw : Weights R w) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    Weights (insert 0 (grid k R)) (testWeight k w b) := by
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simpa [testWeight] using sub_nonneg.mpr hb.2
    · obtain ⟨⟨x,j⟩,hm,rfl⟩ := Finset.mem_image.mp hi
      simp only [Finset.mem_product,Finset.mem_range] at hm
      rw [test_on_code hk hm.2]
      exact div_nonneg (mul_nonneg hb.1 (hw.1 _ hm.1)) (Nat.cast_nonneg _)
  · rw [Finset.sum_insert (no_zero_grid k R),mass_grid_row]
    simp_rw [row_test hk]
    rw [← Finset.mul_sum,hw.2,mul_one]
    simp [testWeight]

theorem test_objective {k : ℕ} (hk : 0 < k) {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {w : ℕ→ℝ} (hw : Weights R w) (b : ℝ) :
    cubic (edges k R T) (testWeight k w b) =
      poly (cubic T w) (1-(k:ℝ)⁻¹) b := by
  let t := tagMass k R (testWeight k w b)
  have ht (j : ℕ) (hj : j ∈ Finset.range k) : t j = b/(k:ℝ) :=
    tag_test hk hw b (Finset.mem_range.mp hj)
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have ht1 : ∑ j ∈ Finset.range k, t j = b := by
    rw [Finset.sum_congr rfl ht,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  have ht2 : ∑ j ∈ Finset.range k,t j^2 = b^2/(k:ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [ht j hj]),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  have hp := two_sum_pair (Finset.range k) t
  rw [ht1,ht2] at hp
  have hs : 2 * ∑ p ∈ ltPairs (Finset.range k),t p.1*t p.2 =
      (1-(k:ℝ)⁻¹)*b^2 := by
    rw [hp,sub_mul,one_mul,inv_mul_eq_div]
  rw [edge_cubic]
  rw [show rowMass k (testWeight k w b) = (fun i => b*w i) by funext i; exact row_test hk w b i,
    cubic_scale]
  unfold poly
  rw [show testWeight k w b 0 = 1-b by simp [testWeight]]
  change b^3 * cubic T w + 6*(1-b)*(∑ p ∈ ltPairs (Finset.range k),t p.1*t p.2) = _
  linear_combination 3*(1-b)*hs

theorem spectrum_link_finite {x : ℝ} (hx : x ∈ Spectrum) {k : ℕ} (hk : 2 ≤ k)
    (hxt : x ≤ 1-(k:ℝ)⁻¹) : theta x (1-(k:ℝ)⁻¹) ∈ Spectrum := by
  let t := 1-(k:ℝ)⁻¹
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < t := by
    dsimp [t]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  obtain ⟨hu,b,hb,hbm⟩ := max_eq ht hxt
  have hθ : 0 ≤ theta x t := by
    unfold theta
    positivity
  refine ⟨hθ,?_⟩
  intro ε hε
  obtain ⟨R,T,w,hT,hw,hval,hup⟩ := hx.2 ε hε
  refine ⟨insert 0 (grid k R),edges k R T,testWeight k w b,valid_edges hT,
    test_feasible (by omega) hw hb,?_,?_⟩
  · rw [test_objective (by omega) hw,← hbm]
    unfold poly
    have hb3 : b^3 ≤ 1 := by nlinarith [pow_le_pow_left₀ hb.1 hb.2 3]
    have hg : 0 < ε + (cubic T w-x)*b^3 := by
      have hmul : cubic T w-x ≤ (cubic T w-x)*b^3 := by
        simpa using mul_le_mul_of_nonpos_left hb3 (sub_nonpos.mpr (hup _ hw))
      linarith
    linarith
  · intro u hu'
    refine (linked_upper (by omega) hT hup hu').trans (hu _ ?_)
    have hm := hu'.2
    rw [Finset.sum_insert (no_zero_grid k R),mass_grid_row] at hm
    have h0 : 0 ≤ u 0 := hu'.1 0 (Finset.mem_insert_self _ _)
    refine ⟨Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => ?_)),by linarith⟩
    exact hu'.1 _ (Finset.mem_insert_of_mem (code_mem_grid hi (Finset.mem_range.mp hj)))

theorem theta_increasing_second {x s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hx : x ≤ s) :
    theta x s ≤ theta x t := by
  obtain ⟨_,b,hb,he⟩ := max_eq hs hx
  rw [← he]
  refine le_trans ?_ ((max_eq (hs.trans_le hst) (hx.trans hst)).1 b hb)
  unfold poly
  have h := mul_le_mul_of_nonneg_right hst (show 0 ≤ 3*(1-b)*b^2 by
    have hb' := sub_nonneg.mpr hb.2
    positivity)
  linarith

theorem spectrum_link_one {x : ℝ} (hx : x ∈ Spectrum) (hx1 : x ≤ 1) :
    theta x 1 ∈ Spectrum := by
  rcases hx1.lt_or_eq with hx1|rfl
  · let t : ℕ → ℝ := fun n => 1-((n+2:ℕ):ℝ)⁻¹
    have hN : Tendsto (fun n : ℕ => n+2) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b,fun n hn => by omega⟩)
    have hi : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto t atTop (𝓝 1) := by
      unfold t
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hi.comp hN)
    have hθ : Tendsto (fun n => theta x (t n)) atTop (𝓝 (theta x 1)) := by
      unfold theta
      exact ((tendsto_const_nhds (x := (4:ℝ))).mul (ht.pow 3)).div
        (((tendsto_const_nhds (x := (3 : ℝ))).mul ht).sub tendsto_const_nhds |>.pow 2)
        (by
          have hh : (3:ℝ)*1-x ≠ 0 := by linarith
          exact pow_ne_zero 2 hh)
    apply spectrum_closed_from_below
    intro ε hε
    obtain ⟨n,hlt,hn⟩ := ((ht.eventually_const_lt hx1).and
      (hθ.eventually_const_lt (show theta x 1 - ε < theta x 1 by linarith))).exists
    have htn : t n ≤ 1 := by unfold t; exact sub_le_self _ (by positivity)
    have ht0 : 0 < t n := by
      unfold t
      apply sub_pos.mpr
      apply inv_lt_one_of_one_lt₀
      exact_mod_cast (show 1 < n+2 by omega)
    exact ⟨theta x (t n),spectrum_link_finite hx (show 2 ≤ n+2 by omega) hlt.le,
      hn,theta_increasing_second ht0 htn hlt.le⟩
  · norm_num [theta]
    exact hx

theorem full_spectrum_from_book_interval
    (hbase : Set.Icc (4/9 : ℝ) (162/361) ⊆ Spectrum) :
    Set.Icc (4/9 : ℝ) 1 ⊆ Spectrum := by
  apply extend_three_links hbase spectrum_closed_from_below
  intro t ht x hxt hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · have h : (1:ℝ)-(2:ℝ)⁻¹ = 1/2 := by norm_num
    rw [← h]
    apply spectrum_link_finite hx (k:=2) (by decide)
    norm_num at hxt ⊢
    exact hxt.2
  · have h : (1:ℝ)-(3:ℝ)⁻¹ = 2/3 := by norm_num
    rw [← h]
    apply spectrum_link_finite hx (k:=3) (by decide)
    norm_num at hxt ⊢
    exact hxt.2
  · exact spectrum_link_one hx hxt.2

end P837Product

namespace P837Range
theorem complete_frozen_from_spectrum (hR : Set.Icc (4/9 : ℝ) 1 ⊆ Spectrum) :
    (letI := Classical.propDecidable;
    let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
      (H.card : ℝ) / (n.choose r : ℝ);
    let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
      ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
        ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
          (∀ n, ∀ e ∈ G n, e.card = r) →
          (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
            else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
          ∃ S : (n : ℕ) → Finset (Fin (v n)),
            Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
            β < Filter.atTop.liminf
              (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
                ((S n).card.choose r : ℝ));
    (∀ (n r : ℕ) (H : Finset (Finset (Fin n))), (∀ e ∈ H, e.card = r) → 0 ≤ density r H ∧ density r H ≤ 1) →
    (∀ (r : ℕ) (α β : ℝ), jump r α β false → jump r α β true) →
    ∀ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 →
      (∃ β : ℝ, α < β ∧ jump 3 α β true ∧ ∀ γ : ℝ, β ≤ γ → ¬ jump 3 α γ false) →
      α < 4/9) := by
  dsimp only
  intro _ _ α hα ⟨β,hαβ,hjump,_⟩
  by_contra! hc
  let x := (α + min β 1) / 2
  have hh : α < min β 1 := lt_min hαβ hα.2
  have hax : α < x := by dsimp [x]; linarith
  have hxm : x < min β 1 := by dsimp [x]; linarith
  have hx : x ∈ Spectrum := hR ⟨hc.trans hax.le,hxm.le.trans (min_le_right _ _)⟩
  apply no_jump_of_spectrum hax hx (hxm.trans_le (min_le_left _ _))
  intro v hv G hG ht
  obtain ⟨S,hS,hlim⟩ := hjump v hv G hG (by split <;> first | exact ht | contradiction)
  refine ⟨S,hS,?_⟩
  have heq (n : ℕ) : @Finset.filter (Finset (Fin (v n))) (fun e => e ⊆ S n)
      (Classical.decPred _) (G n) = (G n).filter (fun e => e ⊆ S n) :=
    Finset.filter_congr_decidable _ _ _
  change β < liminf (fun n => (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
    ((S n).card.choose 3 : ℝ)) atTop
  have hef :
      (fun n : ℕ => ((@Finset.filter (Finset (Fin (v n))) (fun e => e ⊆ S n)
        (Classical.decPred _) (G n)).card : ℝ) / ((S n).card.choose 3 : ℝ)) =
      (fun n : ℕ => (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
        ((S n).card.choose 3 : ℝ)) := by
    funext n
    rw [heq n]
  exact (congrArg (fun f : ℕ → ℝ => β < liminf f atTop) hef) ▸ hlim

end P837Range
open scoped BigOperators
namespace P837Substitution
open P837Range P837Glue P837Product

def liftWord (k i : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (P837Product.code k i p.1,P837Product.code k i p.2.1,P837Product.code k i p.2.2)

def inner (k : ℕ) (R : Finset ℕ) (B : ℕ → Finset (ℕ × ℕ × ℕ)) :=
  R.biUnion (fun i => (B i).image (liftWord k i))

def substitution (k : ℕ) (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (B : ℕ → Finset (ℕ × ℕ × ℕ)) := gridTriples k T ∪ inner k R B

theorem lift_inj (k i : ℕ) : Function.Injective (liftWord k i) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun q => q.2.1) h
  have h3 := congrArg (fun q => q.2.2) h
  simp only [liftWord,P837Product.code] at h1 h2 h3
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem mem_inner {k : ℕ} {R : Finset ℕ} {B : ℕ → Finset (ℕ × ℕ × ℕ)}
    {p : ℕ × ℕ × ℕ} (hp : p ∈ inner k R B) :
    ∃ i ∈ R, ∃ q ∈ B i, liftWord k i q = p := by
  obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi'
  exact ⟨i,hi,q,hq,rfl⟩

theorem inner_disjoint {k : ℕ} {R : Finset ℕ} {B : ℕ → Finset (ℕ × ℕ × ℕ)}
    (hk : 0 < k) (hB : ∀ i ∈ R, Valid (Finset.range k) (B i)) :
    (R : Set ℕ).PairwiseDisjoint (fun i => (B i).image (liftWord k i)) := by
  intro i hi j hj hij
  change Disjoint ((B i).image (liftWord k i)) ((B j).image (liftWord k j))
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hq
  have h := congrArg Prod.fst he
  change P837Product.code k j v.1 = P837Product.code k i u.1 at h
  have h' := (code_inj (Finset.mem_range.mp (hB j hj v hv).2.2.1)
    (Finset.mem_range.mp (hB i hi u hu).2.2.1) h).1
  exact hij h'.symm

theorem outer_inner_disjoint {k : ℕ} {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {B : ℕ → Finset (ℕ × ℕ × ℕ)} (hT : Valid R T)
    (hB : ∀ i ∈ R, Valid (Finset.range k) (B i)) :
    Disjoint (gridTriples k T) (inner k R B) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨⟨t,a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨i,hi,u,hu,he⟩ := mem_inner hq
  simp only [Finset.mem_product,Finset.mem_range] at ht
  have h1 := congrArg Prod.fst he
  have h2 := congrArg (fun q => q.2.1) he
  change P837Product.code k i u.1 = P837Product.code k t.1 a at h1
  change P837Product.code k i u.2.1 = P837Product.code k t.2.1 b at h2
  have hi1 := (code_inj (Finset.mem_range.mp (hB i hi u hu).2.2.1) ht.2.1 h1).1
  have hi2 := (code_inj (Finset.mem_range.mp (hB i hi u hu).2.2.2.1) ht.2.2.1 h2).1
  exact (ne_of_lt (hT t ht.1).1) (hi1.symm.trans hi2)

theorem substitution_valid {k : ℕ} {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {B : ℕ → Finset (ℕ × ℕ × ℕ)} (hT : Valid R T)
    (hB : ∀ i ∈ R, Valid (Finset.range k) (B i)) : Valid (grid k R) (substitution k R T B) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp|hp
  · obtain ⟨⟨t,a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_product,Finset.mem_range] at ht
    obtain ⟨h1,h2,h3,h4,h5⟩ := hT t ht.1
    exact ⟨code_order h1 ht.2.1,code_order h2 ht.2.2.1,code_mem_grid h3 ht.2.1,
      code_mem_grid h4 ht.2.2.1,code_mem_grid h5 ht.2.2.2⟩
  · obtain ⟨i,hi,u,hu,rfl⟩ := mem_inner hp
    obtain ⟨h1,h2,h3,h4,h5⟩ := hB i hi u hu
    refine ⟨?_,?_,code_mem_grid hi (Finset.mem_range.mp h3),code_mem_grid hi (Finset.mem_range.mp h4),
      code_mem_grid hi (Finset.mem_range.mp h5)⟩
    · simp only [liftWord,P837Product.code]; omega
    · simp only [liftWord,P837Product.code]; omega

theorem substitution_cubic {k : ℕ} (hk : 0 < k)
    {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)} {B : ℕ → Finset (ℕ × ℕ × ℕ)}
    (hT : Valid R T) (hB : ∀ i ∈ R, Valid (Finset.range k) (B i)) (w : ℕ → ℝ) :
    cubic (substitution k R T B) w = cubic T (rowMass k w) +
      ∑ i ∈ R,cubic (B i) (fun j => w (P837Product.code k i j)) := by
  unfold substitution
  have he (i : ℕ) :
      cubic ((B i).image (liftWord k i)) w = cubic (B i) (fun j => w (P837Product.code k i j)) := by
    unfold cubic
    rw [Finset.sum_image (lift_inj k i).injOn]
    rfl
  have hi : cubic (inner k R B) w = ∑ i ∈ R,cubic (B i) (fun j => w (P837Product.code k i j)) := by
    unfold inner
    simp_rw [← he]
    unfold cubic
    rw [Finset.sum_biUnion (inner_disjoint hk hB),Finset.mul_sum]
  rw [← grid_cubic,← hi]
  unfold cubic
  rw [Finset.sum_union (outer_inner_disjoint hT hB),mul_add]

end P837Substitution
open scoped BigOperators
namespace P837Substitution
open P837Range P837Glue P837Product

noncomputable def functional (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (coeff z : ℕ → ℝ) : ℝ :=
  cubic T z + ∑ i ∈ R, coeff i * (z i)^3

theorem substitution_bound {k : ℕ} (hk : 0 < k)
    {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {B : ℕ → Finset (ℕ × ℕ × ℕ)} {coeff w : ℕ → ℝ}
    (hT : Valid R T) (hB : ∀ i ∈ R, Valid (Finset.range k) (B i))
    (hw : Weights (grid k R) w)
    (hb : ∀ i ∈ R, ∀ p, Weights (Finset.range k) p → cubic (B i) p ≤ coeff i) :
    Weights R (rowMass k w) ∧
    cubic (substitution k R T B) w ≤ functional R T coeff (rowMass k w) := by
  have hnon (i : ℕ) (hi : i ∈ R) (j : ℕ) (hj : j ∈ Finset.range k) :
      0 ≤ w (P837Product.code k i j) := hw.1 _ (code_mem_grid hi (Finset.mem_range.mp hj))
  refine ⟨⟨fun i hi => Finset.sum_nonneg (hnon i hi),?_⟩,?_⟩
  · rw [← mass_grid_row,hw.2]
  · rw [substitution_cubic hk hT hB]
    unfold functional
    apply add_le_add_right
    exact Finset.sum_le_sum (fun i hi => cubic_le_mass _ _ (hB i hi) (hnon i hi) (hb i hi))

noncomputable def productWeight (k : ℕ) (z : ℕ → ℝ) (p : ℕ → ℕ → ℝ) (x : ℕ) : ℝ :=
  z ((x-1)/k) * p ((x-1)/k) ((x-1) % k)

theorem product_on_code {k : ℕ} (hk : 0 < k) (z : ℕ → ℝ) (p : ℕ → ℕ → ℝ)
    (i j : ℕ) (hj : j < k) :
    productWeight k z p (P837Product.code k i j) = z i * p i j := by
  unfold productWeight
  rw [code_row hk hj,code_tag hj]

theorem product_rows {k : ℕ} (hk : 0 < k)
    {R : Finset ℕ} {z : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    (hp : ∀ i ∈ R, Weights (Finset.range k) (p i))
    (i : ℕ) (hi : i ∈ R) :
    rowMass k (productWeight k z p) i = z i := by
  unfold rowMass
  rw [Finset.sum_congr rfl (fun j hj => product_on_code hk z p i j (Finset.mem_range.mp hj)),
    ← Finset.mul_sum,(hp i hi).2,mul_one]

theorem product_weight {k : ℕ} (hk : 0 < k) {R : Finset ℕ}
    {z : ℕ → ℝ} {p : ℕ → ℕ → ℝ} (hz : Weights R z)
    (hp : ∀ i ∈ R, Weights (Finset.range k) (p i)) :
    Weights (grid k R) (productWeight k z p) := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_product] at hm
    rw [product_on_code hk z p i j (Finset.mem_range.mp hm.2)]
    exact mul_nonneg (hz.1 i hm.1) ((hp i hm.1).1 j hm.2)
  · rw [mass_grid_row,Finset.sum_congr rfl (product_rows hk hp),hz.2]

theorem substitution_product {k : ℕ} (hk : 0 < k)
    {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {B : ℕ → Finset (ℕ × ℕ × ℕ)} {z : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    (hT : Valid R T) (hB : ∀ i ∈ R, Valid (Finset.range k) (B i))
    (hp : ∀ i ∈ R, Weights (Finset.range k) (p i)) :
    cubic (substitution k R T B) (productWeight k z p) =
      functional R T (fun i => cubic (B i) (p i)) z := by
  rw [substitution_cubic hk hT hB]
  unfold functional
  congr 1
  · exact cubic_congr R T hT (product_rows hk hp)
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm, ← cubic_scale]
    exact cubic_congr _ _ (hB i hi)
      (fun j hj => product_on_code hk z p i j (Finset.mem_range.mp hj))

end P837Substitution
open scoped BigOperators
namespace P837Substitution
open P837Range P837Glue P837Product

noncomputable def zeroPad (R : Finset ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ∈ R then w i else 0

theorem sum_pad {R K : Finset ℕ} (h : R ⊆ K) (w : ℕ → ℝ) :
    (∑ i ∈ K, zeroPad R w i) = ∑ i ∈ R,w i := by
  calc
    _ = ∑ i ∈ R,zeroPad R w i := (Finset.sum_subset h (fun i _ hi => by simp [zeroPad,hi])).symm
    _ = _ := Finset.sum_congr rfl (fun i hi => by simp [zeroPad,hi])

theorem padded_weights {R K : Finset ℕ} (h : R ⊆ K) {w : ℕ → ℝ}
    (hw : Weights R w) : Weights K (zeroPad R w) := by
  refine ⟨?_,(sum_pad h w).trans hw.2⟩
  intro i hi
  by_cases hr : i ∈ R
  · simpa [zeroPad,hr] using hw.1 i hr
  · simp [zeroPad,hr]

theorem valid_mono {R K : Finset ℕ} (h : R ⊆ K) {T : Finset (ℕ × ℕ × ℕ)}
    (hT : Valid R T) : Valid K T := by
  intro p hp
  obtain ⟨h1,h2,h3,h4,h5⟩ := hT p hp
  exact ⟨h1,h2,h h3,h h4,h h5⟩

theorem range_bound_of_subset {R K : Finset ℕ} (h : R ⊆ K) {T : Finset (ℕ × ℕ × ℕ)}
    (hT : Valid R T) {q : ℝ} (hq : 0 ≤ q)
    (hb : ∀ u, Weights R u → cubic T u ≤ q) :
    ∀ u, Weights K u → cubic T u ≤ q := by
  intro u hu
  have h₁ := cubic_le_mass R T hT (fun i hi => hu.1 i (h hi)) hb
  have hnon : 0 ≤ ∑ i ∈ R,u i := Finset.sum_nonneg (fun i hi => hu.1 i (h hi))
  have hle : ∑ i ∈ R,u i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hu.1 i hi)).trans_eq hu.2
  have hpow : (∑ i ∈ R,u i)^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ hnon hle 3
  exact h₁.trans (by simpa using mul_le_mul_of_nonneg_left hpow hq)

theorem functional_loss {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)} {q q' z : ℕ → ℝ}
    (hz : Weights R z) {δ : ℝ} (hδ : 0 ≤ δ)
    (hqq : ∀ i ∈ R,q i - δ ≤ q' i) :
    functional R T q z - δ ≤ functional R T q' z := by
  have h1 (i : ℕ) (hi : i ∈ R) : z i ≤ 1 :=
    (Finset.single_le_sum (f:=z) hz.1 hi).trans_eq hz.2
  have h3 (i : ℕ) (hi : i ∈ R) : (z i)^3 ≤ z i := by
    have hsq := pow_le_pow_left₀ (hz.1 i hi) (h1 i hi) 2
    have hprod := mul_le_mul_of_nonneg_left hsq (hz.1 i hi)
    rw [one_pow,mul_one] at hprod
    simpa only [pow_succ',pow_one] using hprod
  have hsum : ∑ i ∈ R,(z i)^3 ≤ 1 := (Finset.sum_le_sum h3).trans_eq hz.2
  have hbig : ∑ i ∈ R,(q i - δ)*(z i)^3 ≤ ∑ i ∈ R,q' i * (z i)^3 :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hqq i hi) (pow_nonneg (hz.1 i hi) 3))
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hbig
  have hprod := mul_le_mul_of_nonneg_left hsum hδ
  unfold functional
  linarith

theorem spectrum_substitution (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (coeff : ℕ → ℝ) {y : ℝ} (hT : Valid R T)
    (hcoeff : ∀ i ∈ R, coeff i ∈ Spectrum)
    (hup : ∀ z, Weights R z → functional R T coeff z ≤ y)
    (hlow : ∀ ε > (0 : ℝ), ∃ z, Weights R z ∧ y - ε < functional R T coeff z) :
    y ∈ Spectrum := by
  classical
  obtain ⟨z₀,hz₀,_⟩ := hlow 1 zero_lt_one
  have hc0 : 0 ≤ cubic T z₀ := by
    unfold cubic
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨_,_,h1,h2,h3⟩ := hT p hp
    exact mul_nonneg (hz₀.1 _ h1) (mul_nonneg (hz₀.1 _ h2) (hz₀.1 _ h3))
  refine ⟨le_trans (add_nonneg hc0 (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hcoeff i hi).1 (pow_nonneg (hz₀.1 i hi) 3))) (hup z₀ hz₀),?_⟩
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨z,hz,hzval⟩ := hlow δ hδ
  have hd (i : R) : ∃ (S : Finset ℕ) (B : Finset (ℕ × ℕ × ℕ)) (p : ℕ → ℝ),
      Valid S B ∧ Weights S p ∧ coeff i - δ < cubic B p ∧
      ∀ u, Weights S u → cubic B u ≤ coeff i :=
    (hcoeff i i.2).2 δ hδ
  choose S B p hV hW hv hU using hd
  let S' (i : ℕ) : Finset ℕ := if h : i ∈ R then S ⟨i,h⟩ else ∅
  let B' (i : ℕ) : Finset (ℕ × ℕ × ℕ) := if h : i ∈ R then B ⟨i,h⟩ else ∅
  let p' (i j : ℕ) : ℝ := if h : i ∈ R then p ⟨i,h⟩ j else 0
  have hV' (i : ℕ) (hi : i ∈ R) : Valid (S' i) (B' i) := by
    simpa [S',B',hi] using hV ⟨i,hi⟩
  have hW' (i : ℕ) (hi : i ∈ R) : Weights (S' i) (p' i) := by
    simpa [S',p',hi] using hW ⟨i,hi⟩
  have hv' (i : ℕ) (hi : i ∈ R) : coeff i - δ < cubic (B' i) (p' i) := by
    simpa [B',p',hi] using hv ⟨i,hi⟩
  have hU' (i : ℕ) (hi : i ∈ R) : ∀ u, Weights (S' i) u → cubic (B' i) u ≤ coeff i := by
    simpa [S',B',hi] using hU ⟨i,hi⟩
  let K := R.biUnion S'
  let k := K.sup id + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hS (i : ℕ) (hi : i ∈ R) : S' i ⊆ Finset.range k := by
    intro j hj
    have hmem : j ∈ K := Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hmem))
  let pPad (i : ℕ) : ℕ → ℝ := zeroPad (S' i) (p' i)
  have hVPad (i : ℕ) (hi : i ∈ R) : Valid (Finset.range k) (B' i) :=
    valid_mono (hS i hi) (hV' i hi)
  have hWPad (i : ℕ) (hi : i ∈ R) : Weights (Finset.range k) (pPad i) :=
    padded_weights (hS i hi) (hW' i hi)
  have hpv (i : ℕ) (hi : i ∈ R) : cubic (B' i) (pPad i) = cubic (B' i) (p' i) :=
    cubic_congr (S' i) (B' i) (hV' i hi) (fun j hj => by simp [pPad,zeroPad,hj])
  have hb (i : ℕ) (hi : i ∈ R) : ∀ u, Weights (Finset.range k) u → cubic (B' i) u ≤ coeff i :=
    range_bound_of_subset (hS i hi) (hV' i hi) (hcoeff i hi).1 (hU' i hi)
  refine ⟨grid k R,substitution k R T B',productWeight k z pPad,
    substitution_valid hT hVPad,product_weight hk hz hWPad,?_,?_⟩
  · rw [substitution_product hk hT hVPad hWPad]
    have hp : functional R T coeff z - δ ≤ functional R T (fun i => cubic (B' i) (pPad i)) z :=
      functional_loss hz hδ.le (fun i hi => by rw [hpv i hi]; exact (hv' i hi).le)
    dsimp [δ] at hp hzval
    linarith
  · intro w hw
    obtain ⟨hM,hW⟩ := substitution_bound hk hT hVPad hw hb
    exact hW.trans (hup _ hM)

end P837Substitution
open scoped BigOperators Topology
namespace P837Substitution
open P837Range P837Glue

noncomputable def extendWeight (R : Finset ℕ) (z : R → ℝ) (i : ℕ) : ℝ :=
  if h : i ∈ R then z ⟨i,h⟩ else 0

theorem sum_extend (R : Finset ℕ) (z : R → ℝ) :
    (∑ i ∈ R, extendWeight R z i) = ∑ i : R,z i := by
  classical
  rw [← Finset.sum_attach R (extendWeight R z)]
  apply Finset.sum_congr rfl
  intro i hi
  simp [extendWeight,i.2]

theorem extend_weights {R : Finset ℕ} {z : R → ℝ} (hz : z ∈ stdSimplex ℝ R) :
    Weights R (extendWeight R z) := by
  refine ⟨?_,(sum_extend R z).trans hz.2⟩
  intro i hi
  simpa [extendWeight,hi] using hz.1 ⟨i,hi⟩

theorem restrict_weights {R : Finset ℕ} {z : ℕ → ℝ} (hz : Weights R z) :
    (fun i : R => z i) ∈ stdSimplex ℝ R := by
  refine ⟨fun i => hz.1 i i.2,?_⟩
  change (∑ i ∈ R.attach,z i) = 1
  rw [Finset.sum_attach]
  exact hz.2

theorem extend_continuous (R : Finset ℕ) (i : ℕ) :
    Continuous (fun z : R → ℝ => extendWeight R z i) := by
  by_cases h : i ∈ R
  · simpa only [extendWeight,dif_pos h] using
      (continuous_apply (⟨i,h⟩ : R) : Continuous fun z : R → ℝ => z ⟨i,h⟩)
  · simpa only [extendWeight,dif_neg h] using
      (continuous_const : Continuous fun _ : R → ℝ => (0:ℝ))

theorem exists_functional_maximum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℕ → ℝ) :
    ∃ u, Weights R u ∧ ∀ v, Weights R v → functional R T q v ≤ functional R T q u := by
  classical
  let f (z : R → ℝ) := functional R T q (extendWeight R z)
  have hc : Continuous f := by
    unfold f functional cubic
    refine (continuous_const.mul (continuous_finsetSum T (fun p _ => ?_))).add
      (continuous_finsetSum R (fun i _ => continuous_const.mul ((extend_continuous R i).pow 3)))
    exact (extend_continuous R p.1).mul
      ((extend_continuous R p.2.1).mul (extend_continuous R p.2.2))
  obtain ⟨i,hi⟩ := hR
  obtain ⟨z,hz,hmax⟩ := (isCompact_stdSimplex ℝ R).exists_isMaxOn
    ⟨Pi.single ⟨i,hi⟩ 1,single_mem_stdSimplex ℝ (⟨i,hi⟩ : R)⟩ hc.continuousOn
  refine ⟨extendWeight R z,extend_weights hz,?_⟩
  intro v hv
  have hm := hmax (restrict_weights hv)
  change functional R T q (extendWeight R (fun i : R => v i)) ≤ _ at hm
  have he (j : ℕ) (hj : j ∈ R) :
      extendWeight R (fun i : R => v i) j = v j := by simp [extendWeight,hj]
  unfold functional at hm ⊢
  rwa [P837Product.cubic_congr R T hT he,
    Finset.sum_congr rfl (fun j hj => by rw [he j hj])] at hm

def IsOptimum (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (q : ℕ → ℝ) (y : ℝ) : Prop :=
  (∀ v, Weights R v → functional R T q v ≤ y) ∧
  ∃ u, Weights R u ∧ functional R T q u = y

theorem optimum_lipschitz {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q q' : ℕ → ℝ} {y y' δ : ℝ} (hδ : 0 ≤ δ)
    (hy : IsOptimum R T q y) (hy' : IsOptimum R T q' y')
    (h : ∀ i ∈ R, |q i-q' i| ≤ δ) : |y-y'| ≤ δ := by
  obtain ⟨u,hu,huv⟩ := hy.2
  obtain ⟨v,hv,hvv⟩ := hy'.2
  have h1 : functional R T q u - δ ≤ y' := (functional_loss hu hδ (fun i hi => by
    linarith [(abs_le.mp (h i hi)).2])).trans (hy'.1 _ hu)
  have h2 : functional R T q' v - δ ≤ y := (functional_loss hv hδ (fun i hi => by
    linarith [(abs_le.mp (h i hi)).1])).trans (hy.1 _ hv)
  rw [huv] at h1
  rw [hvv] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem optimum_monotone {R : Finset ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    {q q' : ℕ → ℝ} {y y' : ℝ}
    (hy : IsOptimum R T q y) (hy' : IsOptimum R T q' y')
    (h : ∀ i ∈ R, q i ≤ q' i) : y ≤ y' := by
  obtain ⟨u,hu,huv⟩ := hy.2
  have h1 := (functional_loss hu (show (0:ℝ) ≤ 0 by rfl) (fun i hi => by simpa using h i hi)).trans
    (hy'.1 _ hu)
  simpa [huv] using h1

theorem spectrum_optimum (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (q : ℕ → ℝ) {y : ℝ} (hT : Valid R T)
    (hq : ∀ i ∈ R, q i ∈ Spectrum) (hy : IsOptimum R T q y) : y ∈ Spectrum := by
  refine spectrum_substitution R T q hT hq hy.1 ?_
  intro ε hε
  obtain ⟨u,hu,huv⟩ := hy.2
  exact ⟨u,hu,by rw [huv]; linarith⟩

end P837Substitution
open scoped BigOperators Topology
namespace P837Substitution
open P837Range

noncomputable def optimum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℕ → ℝ) : ℝ :=
  functional R T q (Classical.choose (exists_functional_maximum R hR T hT q))

theorem isOptimum_optimum (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℕ → ℝ) :
    IsOptimum R T q (optimum R hR T hT q) := by
  refine ⟨(Classical.choose_spec (exists_functional_maximum R hR T hT q)).2,?_⟩
  exact ⟨_,(Classical.choose_spec (exists_functional_maximum R hR T hT q)).1,rfl⟩

theorem optimum_param_lipschitz (R : Finset ℕ) (hR : R.Nonempty)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : Valid R T) (q : ℝ → ℕ → ℝ)
    (h : ∀ a b, ∀ i ∈ R, |q a i - q b i| ≤ |a-b|) :
    LipschitzWith 1 (fun a => optimum R hR T hT (q a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h' := optimum_lipschitz (abs_nonneg (a-b))
    (isOptimum_optimum R hR T hT (q a)) (isOptimum_optimum R hR T hT (q b)) (h a b)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h'

noncomputable def moveCoeff (q : ℕ → ℝ) (S : Finset ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  q i + (if i ∈ S then t else 0)

theorem functional_moveCoeff (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (q z : ℕ → ℝ)
    (S : Finset ℕ) (hS : S ⊆ R) (a b : ℝ) :
    functional R T (moveCoeff q S b) z =
      functional R T (moveCoeff q S a) z + (b-a) * ∑ i ∈ S, (z i)^3 := by
  have hf : ∑ i ∈ R, (if i ∈ S then b-a else 0)*z i^3 =
      (b-a) * ∑ i ∈ S, z i^3 := by
    rw [Finset.mul_sum]
    have hsum := Finset.sum_subset hS
      (f := fun i => (if i ∈ S then b-a else 0)*z i^3)
      (fun i _ hi => by simp [hi])
    rw [← hsum]
    exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  have hs : ∑ i ∈ R, moveCoeff q S b i * z i^3 =
      (∑ i ∈ R, moveCoeff q S a i * z i^3) +
        ∑ i ∈ R, (if i ∈ S then b-a else 0)*z i^3 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i ∈ S <;> simp [moveCoeff,h] <;> ring
  unfold functional
  rw [hs,hf,add_assoc]

theorem optimum_moveCoeff_bracket (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (q : ℕ → ℝ) (S : Finset ℕ) (hS : S ⊆ R) {a b y y' : ℝ}
    (hy : IsOptimum R T (moveCoeff q S a) y)
    (hy' : IsOptimum R T (moveCoeff q S b) y') :
    ∃ u v, Weights R u ∧ Weights R v ∧
      functional R T (moveCoeff q S a) u = y ∧
      functional R T (moveCoeff q S b) v = y' ∧
      (b-a)*(∑ i ∈ S,(u i)^3) ≤ y'-y ∧
      y'-y ≤ (b-a)*(∑ i ∈ S,(v i)^3) := by
  obtain ⟨u,hu,huv⟩ := hy.2
  obtain ⟨v,hv,hvv⟩ := hy'.2
  refine ⟨u,v,hu,hv,huv,hvv,?_,?_⟩
  · have hh := hy'.1 u hu
    rw [functional_moveCoeff R T q u S hS a b,huv] at hh
    linarith
  · have hh := hy.1 v hv
    rw [functional_moveCoeff R T q v S hS a b] at hvv
    linarith

end P837Substitution
end PMCombined41

/- Proof module: Bridge. -/
section PMCombined42

namespace P837ConeBridge
open scoped BigOperators
open P837SparseCone P837Substitution P837Range

def lab {n : ℕ} : Fin n ↪ ℕ :=
  ⟨fun i => i.val+1, fun i j h => Fin.ext (Nat.add_right_cancel h)⟩

lemma mem_leaves {n : ℕ} (i : Fin n) : lab i ∈ P837Star.leaves n := by
  change i.val+1 ∈ Finset.Icc 1 n
  rw [Finset.mem_Icc]
  have := i.isLt
  omega

lemma map_leaves (n : ℕ) : (Finset.univ : Finset (Fin n)).map lab = P837Star.leaves n := by
  ext j
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact mem_leaves i
  · intro hj
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_map.mpr ⟨⟨j-1,by omega⟩,Finset.mem_univ _,by change j-1+1=j; omega⟩

lemma sum_leaves {n : ℕ} (f : ℕ → ℝ) :
    (∑ j ∈ P837Star.leaves n, f j) = ∑ i : Fin n, f (lab i) := by
  rw [← map_leaves, Finset.sum_map]

lemma sum_colors {n : ℕ} (f : ℕ → ℝ) :
    (∑ j ∈ P837Star.colors n, f j) = f 0 + ∑ i : Fin n, f (lab i) := by
  rw [P837Star.colors, Finset.sum_insert (by simp [P837Star.leaves]), sum_leaves]

def put {n : ℕ} (a : ℝ) (y : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j ∈ P837Star.leaves n then y ⟨j-1,by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp h
    omega⟩ else if j=0 then a else 0

@[local simp] lemma put_zero {n : ℕ} (a : ℝ) (y : Fin n → ℝ) : put a y 0 = a := by
  simp [put, P837Star.leaves]

@[local simp] lemma put_lab {n : ℕ} (a : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    put a y (lab i) = y i := by
  rw [put, dif_pos (mem_leaves i)]
  congr 1

lemma weights_iff {n : ℕ} (w : ℕ → ℝ) :
    Weights (P837Star.colors n) w ↔ Feasible (w 0) (fun i : Fin n => w (lab i)) := by
  rw [Weights, Feasible, sum_colors]
  constructor
  · rintro ⟨hn,hs⟩
    exact ⟨hn 0 (by simp [P837Star.colors]), fun i => hn _ (by simp [P837Star.colors,mem_leaves]), hs⟩
  · rintro ⟨h0,hf,hs⟩
    refine ⟨?_,hs⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h0
    · rw [← map_leaves] at hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      exact hf i

variable {n : ℕ} (T : Finset (Finset (Fin n))) (hT : ∀ e ∈ T, e.card=3)

private def sorted (e : ↥T) : Fin 3 ↪o Fin n := e.val.orderEmbOfFin (hT e.val e.property)

private def triple (e : ↥T) : ℕ × ℕ × ℕ :=
  (lab (sorted T hT e 0), lab (sorted T hT e 1), lab (sorted T hT e 2))

private lemma triple_inj : Function.Injective (triple T hT) := by
  intro e f h
  apply Subtype.ext
  have hs : (sorted T hT e : Fin 3 → Fin n) = sorted T hT f := by
    funext i
    fin_cases i
    · exact lab.injective (congrArg Prod.fst h)
    · exact lab.injective (congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) h)
    · exact lab.injective (congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h)
  have he (u : ↥T) : Finset.univ.image (sorted T hT u : Fin 3 → Fin n) = u.val :=
    Finset.image_orderEmbOfFin_univ _ _
  rw [← he e, ← he f, hs]

def bottomEdges : Finset (ℕ × ℕ × ℕ) := T.attach.map ⟨triple T hT, triple_inj T hT⟩

def edges : Finset (ℕ × ℕ × ℕ) := P837Star.star n ∪ bottomEdges T hT

theorem edges_valid : Valid (P837Star.colors n) (edges T hT) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hs | hb
  · exact P837Star.valid n p hs
  · obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hb
    have h01 : sorted T hT e 0 < sorted T hT e 1 := (sorted T hT e).strictMono (by decide)
    have h12 : sorted T hT e 1 < sorted T hT e 2 := (sorted T hT e).strictMono (by decide)
    exact ⟨Nat.add_lt_add_right h01 1, Nat.add_lt_add_right h12 1,
      by simp [triple, P837Star.colors, mem_leaves],
      by simp [triple, P837Star.colors, mem_leaves],
      by simp [triple, P837Star.colors, mem_leaves]⟩

theorem functional_eq (q : Fin n → ℝ) (w : ℕ → ℝ) :
    functional (P837Star.colors n) (edges T hT) (put 0 q) w =
      objective T q (w 0) (fun i : Fin n => w (lab i)) := by
  classical
  have hd : Disjoint (P837Star.star n) (bottomEdges T hT) := by
    apply Finset.disjoint_left.mpr
    intro p hs hb
    obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hb
    have h0 := Finset.mem_singleton.mp (Finset.mem_product.mp hs).1
    change (sorted T hT e 0).val+1=0 at h0
    omega
  have hb : (∑ p ∈ bottomEdges T hT, w p.1*(w p.2.1*w p.2.2)) =
      ∑ e ∈ T, ∏ i ∈ e, w (lab i) := by
    rw [bottomEdges, Finset.sum_map, ← Finset.sum_attach T (fun e => ∏ i ∈ e, w (lab i))]
    apply Finset.sum_congr rfl
    intro e _
    have he : Finset.univ.map (sorted T hT e).toEmbedding = e.val :=
      Finset.map_orderEmbOfFin_univ _ _
    rw [← he, Finset.prod_map, Fin.prod_univ_three]
    simp [triple, mul_assoc]
  have ht := P837Pairs.two_sum_pair (P837Star.leaves n) w
  rw [sum_leaves, sum_leaves] at ht
  rw [functional, P837Glue.cubic, edges, Finset.sum_union hd, hb, sum_colors]
  have hs : (∑ p ∈ P837Star.star n, w p.1 * (w p.2.1 * w p.2.2)) =
      w 0 * ∑ p ∈ P837Pairs.ltPairs (P837Star.leaves n), w p.1*w p.2 := by
    rw [P837Star.star, Finset.sum_product, Finset.sum_singleton, Finset.mul_sum]
  rw [hs]
  simp only [put_zero, zero_mul, zero_add, put_lab, objective, coneMass, bottom]
  linear_combination 3*w 0*ht

theorem cone_isOptimum (q : Fin n → ℝ) :
    IsOptimum (P837Star.colors n) (edges T hT) (put 0 q) (P837SparseCone.optimum T q) := by
  constructor
  · intro w hw
    rw [functional_eq]
    exact le_optimum T q _ _ ((weights_iff w).mp hw)
  · let b := maximizer T q
    refine ⟨put b.1 b.2, (weights_iff _).mpr ?_,?_⟩
    · simpa only [put_zero, put_lab] using maximizer_feasible T q
    · rw [functional_eq]
      simp only [put_zero,put_lab]
      rfl

theorem optimum_eq (q : Fin n → ℝ) :
    P837Substitution.optimum (P837Star.colors n) (by simp [P837Star.colors])
      (edges T hT) (edges_valid T hT) (put 0 q) = P837SparseCone.optimum T q := by
  have hs := isOptimum_optimum (P837Star.colors n) (by simp [P837Star.colors])
    (edges T hT) (edges_valid T hT) (put 0 q)
  have hc := cone_isOptimum T hT q
  obtain ⟨v,hv,hev⟩ := hs.2
  obtain ⟨w,hw,hew⟩ := hc.2
  apply le_antisymm
  · rw [← hev]
    exact hc.1 _ hv
  · rw [← hew]
    exact hs.1 _ hw

end P837ConeBridge

end PMCombined42

/- Proof module: ConeSpectrumFromSparse. -/
section PMCombined43

namespace P837SparseCone
open Finset P837Range P837ConeBridge
open scoped BigOperators

lemma cone_optimum_in_spectrum {n : ℕ} (T : Finset (Finset (Fin n))) (hT : ∀ e∈T,e.card=3)
    (q : Fin n→ℝ) (hq : ∀ i, q i∈Spectrum) :
    optimum T q∈Spectrum := by
  have hzero : (0:ℝ) ∈ Spectrum := by
    simpa [P837Star.level] using P837Star.star_mem_spectrum 1 (by decide)
  refine P837Substitution.spectrum_optimum (P837Star.colors n) (edges T hT)
    (put 0 q) (edges_valid T hT) ?_ (cone_isOptimum T hT q)
  · intro j hj
    rw [P837Star.colors,Finset.mem_insert] at hj
    rcases hj with rfl|hj
    · simpa only [put_zero] using hzero
    · rw [←map_leaves] at hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      simpa only [put_lab] using hq i

theorem starter_approximation (matchLaw : P837Contracts.Sparse) (j : ℕ) :
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ Real.exp (-1000000000) →
      ∃ w∈Spectrum, w ≤ 4/9+ε ∧ 4/9+ε-w ≤ ε*(1/2:ℝ)^j := by
  induction j with
  | zero =>
    intro ε hε hM
    exact ⟨4/9,P837Star.four_ninths_mem_spectrum,by linarith only [hε],by ring_nf; exact le_rfl⟩
  | succ j ih =>
    intro ε hε hM
    by_cases h0 : ε=0
    · subst ε
      exact ⟨4/9,P837Star.four_ninths_mem_spectrum,by simp,by simp⟩
    have hp : 0 < ε := lt_of_le_of_ne hε (Ne.symm h0)
    obtain ⟨T,hT,R,m,hm,u,hu,he⟩ := starter_step matchLaw ε hp hM
    let ε' : ℝ := u-4/9
    have hε' : 0 ≤ ε' := sub_nonneg.mpr hu.1
    have hε'half : ε'≤ε/2 := by dsimp [ε']; linarith only [hu.2]
    obtain ⟨w,hw,hwU,hLoss⟩ := ih ε' hε' (hε'half.trans (by linarith only [hε,hM]))
    have hwle : w ≤ u := by dsimp [ε'] at hwU; linarith only [hwU]
    have hStar : P837Transfer.beta m∈Spectrum := by
      rw [starter_beta_convention]
      exact P837Star.star_mem_spectrum m hm
    let f := fun t=>optimum T (lineCoeff R (fun _=>P837Transfer.beta m) t)
    have hfw : f w∈Spectrum := cone_optimum_in_spectrum T hT _ (fun i=>by
      unfold lineCoeff
      split_ifs
      · exact hw
      · exact hStar)
    have hfu : f u=4/9+ε := he
    have hfu' : f w ≤ f u := line_monotone T R _ hwle
    have hL : f u-f w ≤ u-w := by
      apply optimum_sub_le T _ _ _ (sub_nonneg.mpr hwle)
      intro i
      unfold lineCoeff
      split_ifs
      · exact le_rfl
      · linarith only [hwle]
    refine ⟨f w,hfw,hfu'.trans_eq hfu,?_⟩
    rw [← hfu]
    have hn : 0 ≤ (1/2:ℝ)^j := by positivity
    calc
      _ ≤ u-w := hL
      _ ≤ ε'*(1/2:ℝ)^j := by
        have hh : (4/9:ℝ)+ε'=u := by dsimp [ε']; ring
        simpa only [hh] using hLoss
      _ ≤ (ε/2)*(1/2:ℝ)^j := mul_le_mul_of_nonneg_right hε'half hn
      _ = _ := by rw [pow_succ]; ring

theorem starter_interval (matchLaw : P837Contracts.Sparse) :
    Set.Icc (4/9:ℝ) (4/9+Real.exp (-1000000000)) ⊆ Spectrum := by
  intro p hp
  apply spectrum_closed_from_below
  intro η hη
  let ε := p-4/9
  have hε : 0 ≤ ε := sub_nonneg.mpr hp.1
  have he : ε ≤ Real.exp (-1000000000) := by dsimp [ε]; linarith only [hp.2]
  by_cases h0 : ε=0
  · have hEq : p=(4/9:ℝ) := sub_eq_zero.mp h0
    refine ⟨4/9,P837Star.four_ninths_mem_spectrum,by linarith only [hEq,hη],by rwa [hEq]⟩
  have hpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm h0)
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < η/ε by positivity) (by norm_num : (1/2:ℝ) < 1)
  have hj' := (lt_div_iff₀ hpos).1 hj
  obtain ⟨w,hw,hw1,hw2⟩ := starter_approximation matchLaw j ε hε he
  have hp' : (4/9:ℝ)+ε=p := by dsimp [ε]; ring
  rw [hp'] at hw1 hw2
  exact ⟨w,hw,by nlinarith only [hw2,hj'],hw1⟩

end P837SparseCone

end PMCombined43

/- Proof module: P837SeedFromSparse. -/
section PMCombined44

namespace P837Contracts
open scoped BigOperators

def SpectrumMember (x : ℝ) : Prop :=
  let valid := fun (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) =>
    ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R
  let weights := fun (R : Finset ℕ) (w : ℕ → ℝ) =>
    (∀ i ∈ R, 0 ≤ w i) ∧ (∑ i ∈ R, w i) = 1
  let cubic := fun (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) =>
    6 * ∑ p ∈ T, w p.1 * (w p.2.1 * w p.2.2)
  0 ≤ x ∧ ∀ ε > (0 : ℝ), ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
    valid R T ∧ weights R w ∧ x - ε < cubic T w ∧
    ∀ u, weights R u → cubic T u ≤ x

def Seed : Prop :=
  ∀ x ∈ Set.Icc (4/9:ℝ) (4/9+Real.exp (-1000000000)), SpectrumMember x

theorem seed_from_sparse (m : Sparse) : Seed := by
  intro p hp
  exact P837SparseCone.starter_interval m hp

end P837Contracts

end PMCombined44

theorem goal : (
  (
  ∀ (V : Type) [Fintype V] [DecidableEq V],
      (10:ℝ)^8 ≤ Real.log (Fintype.card V:ℝ) →
      ∃ Q : Finset (Finset V),
        (∀ e ∈ Q, e.card = 3) ∧
        (∀ q : Finset V, q.card = 2 → (Q.filter (fun e => q ⊆ e)).card ≤ 2) ∧
        Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
        (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
          (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
        (∀ S : Finset V, 200 < S.card →
          (S.card:ℝ) ≤ (Fintype.card V:ℝ)/
            (100 * (Real.exp 2000 * (Real.log (Fintype.card V:ℝ))^2)) →
          ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13)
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
  Set.Icc (4/9:ℝ) (4/9 + Real.exp (-1000000000)) ⊆ S
  )
) :=
  by
    exact P837Contracts.seed_from_sparse

end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p837_seed_interval_from_sparse_v1
end
