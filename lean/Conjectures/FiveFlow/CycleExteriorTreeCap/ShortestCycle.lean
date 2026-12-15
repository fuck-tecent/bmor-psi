import Conjectures.FiveFlow.CycleExteriorTreeCap.Base

namespace Conjectures.FiveFlow.CycleExteriorTreeCapProof

lemma nat_le_sum_lt_of_ne {n : ℕ} (a b : Fin n) (hne : a ≠ b) :
    let d1 := (b.val + n - a.val) % n
    let d2 := (a.val + n - b.val) % n
    d1 + d2 = n ∧ 0 < d1 ∧ 0 < d2 := by
  have ha : a.val < n := a.isLt
  have hb : b.val < n := b.isLt
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  by_cases hab : a.val < b.val
  · have h1 : (b.val + n - a.val) % n = b.val - a.val := by
      rw [show b.val + n - a.val = (b.val - a.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have h2 : (a.val + n - b.val) % n = n + a.val - b.val := by
      rw [show a.val + n - b.val = n + a.val - b.val by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega
  · have hba : b.val < a.val := by omega
    have h1 : (b.val + n - a.val) % n = n + b.val - a.val := by
      rw [show b.val + n - a.val = n + b.val - a.val by omega, Nat.mod_eq_of_lt (by omega)]
    have h2 : (a.val + n - b.val) % n = a.val - b.val := by
      rw [show a.val + n - b.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

lemma cycle_arc_circ2 {n m k : ℕ} (t h : Fin m → Fin n) (hk : 3 ≤ k)
    (cycV : Fin k → Fin n) (cycE : Fin k → Fin m)
    (hcycE_inj : Function.Injective cycE)
    (hcyc_adj : ∀ i : Fin k,
      (t (cycE i) = cycV (Prev' k i) ∧ h (cycE i) = cycV i) ∨
      (t (cycE i) = cycV i ∧ h (cycE i) = cycV (Prev' k i)))
    (a b : Fin k) (hab : a ≠ b)
    (P : Finset (Fin m)) (hP_disj : ∀ j : Fin k, cycE j ∉ P)
    (hP_bnd : ∀ v : Fin n,
      (∑ e ∈ P, ((if t e = v then (1 : ZMod 2) else 0) + (if h e = v then 1 else 0))) =
      (if v = cycV a then 1 else 0) + (if v = cycV b then 1 else 0)) :
    ∃ g : Fin m → ZMod 2, Circ2' t h g ∧
      (∀ e, g e ≠ 0 ↔ e ∈ P ∨ ∃ j : Fin ((b.val + k - a.val) % k),
        e = cycE ⟨(a.val + j.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  let d := (b.val + k - a.val) % k
  have hd_pos : 0 < d := (nat_le_sum_lt_of_ne a b hab).2.1
  have hd_lt : d < k := Nat.mod_lt _ (by omega)
  let nextK : Fin k → Fin k := fun x => ⟨(x.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hprev_next : ∀ x : Fin k, Prev' k (nextK x) = x := fun x => by
    apply Fin.ext
    dsimp [Prev', nextK]
    by_cases hx : x.val + 1 < k
    · rw [Nat.mod_eq_of_lt hx, show x.val + 1 + k - 1 = x.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    · have hxk : x.val + 1 = k := by omega
      rw [hxk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  let arcIdx : Fin d → Fin k := fun j => ⟨(a.val + j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have harc_inj : Function.Injective arcIdx := by
    intro j1 j2 heq
    have hv := congrArg Fin.val heq
    dsimp [arcIdx] at hv
    have hj1 : j1.val < k := lt_trans j1.isLt hd_lt
    have hj2 : j2.val < k := lt_trans j2.isLt hd_lt
    have hmod : (a.val + j1.val + 1) % k = (a.val + j2.val + 1) % k := hv
    have heq_val : j1.val = j2.val := by
      by_cases c1 : a.val + j1.val + 1 < k <;> by_cases c2 : a.val + j2.val + 1 < k
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
      · have hmod2 : a.val + j1.val + 1 = a.val + j2.val + 1 - k := by
          rw [Nat.mod_eq_of_lt c1, show a.val + j2.val + 1 = (a.val + j2.val + 1 - k) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
        omega
      · have hmod2 : a.val + j1.val + 1 - k = a.val + j2.val + 1 := by
          rw [show a.val + j1.val + 1 = (a.val + j1.val + 1 - k) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at hmod; exact hmod
        omega
      · have hmod2 : a.val + j1.val + 1 - k = a.val + j2.val + 1 - k := by
          rw [show a.val + j1.val + 1 = (a.val + j1.val + 1 - k) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega),
            show a.val + j2.val + 1 = (a.val + j2.val + 1 - k) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
        omega
    exact Fin.ext heq_val
  let F : Finset (Fin m) := Finset.univ.image (fun j : Fin d => cycE (arcIdx j))
  let g : Fin m → ZMod 2 := fun e => if e ∈ P ∨ e ∈ F then 1 else 0
  refine ⟨g, fun v => ?_, fun e => ?_⟩
  · have hP_F_disj : Disjoint P F := by
      rw [Finset.disjoint_left]; intro e heP heF
      rcases Finset.mem_image.mp heF with ⟨j, _, rfl⟩
      exact hP_disj (arcIdx j) heP
    have hsplit : (∑ e : Fin m, ((if t e = v then g e else 0) + (if h e = v then g e else 0))) =
        (∑ e ∈ P, ((if t e = v then (1 : ZMod 2) else 0) + (if h e = v then 1 else 0))) +
        ∑ j : Fin d, ((if t (cycE (arcIdx j)) = v then (1 : ZMod 2) else 0) +
          (if h (cycE (arcIdx j)) = v then 1 else 0)) := by
      rw [← Finset.sum_subset (f := fun e : Fin m => (if t e = v then g e else 0) + (if h e = v then g e else 0))
        (Finset.subset_univ (P ∪ F)) fun e _ he => by
          simp only [Finset.mem_union, not_or] at he; simp [g, he.1, he.2]]
      rw [Finset.sum_union hP_F_disj]
      congr 1
      · refine Finset.sum_congr rfl fun e he => by simp [g, he]
      · rw [Finset.sum_image (fun j1 _ j2 _ heq => harc_inj (hcycE_inj heq))]
        refine Finset.sum_congr rfl fun j _ => by
          have hjF : cycE (arcIdx j) ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ j)
          simp [g, hjF]
    have harc_bnd : (∑ j : Fin d, ((if t (cycE (arcIdx j)) = v then (1 : ZMod 2) else 0) +
        (if h (cycE (arcIdx j)) = v then 1 else 0))) =
        (if v = cycV a then (1 : ZMod 2) else 0) + (if v = cycV b then 1 else 0) := by
      have hterm : ∀ j : Fin d,
          ((if t (cycE (arcIdx j)) = v then (1 : ZMod 2) else 0) +
            (if h (cycE (arcIdx j)) = v then 1 else 0)) =
          (if cycV ⟨(a.val + j.val) % k, Nat.mod_lt _ (by omega)⟩ = v then 1 else 0) +
          (if cycV ⟨(a.val + j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = v then 1 else 0) := by
        intro j
        have hp_eq : Prev' k (arcIdx j) = ⟨(a.val + j.val) % k, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp [Prev', arcIdx]
          have hstep : (a.val + j.val + 1) % k = (nextK ⟨(a.val + j.val) % k, Nat.mod_lt _ (by omega)⟩).val := by
            dsimp [nextK]; rw [Nat.mod_add_mod]
          have hpn := congrArg Fin.val (hprev_next ⟨(a.val + j.val) % k, Nat.mod_lt _ (by omega)⟩)
          dsimp [Prev', nextK] at hpn
          rwa [Nat.mod_add_mod] at hpn
        rcases hcyc_adj (arcIdx j) with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [ht, hh, hp_eq]
        · rw [ht, hh, hp_eq, add_comm]
      simp_rw [hterm]
      clear hterm
      let φ : ℕ → ZMod 2 := fun r => if cycV ⟨(a.val + r) % k, Nat.mod_lt _ (by omega)⟩ = v then 1 else 0
      have htel : (∑ j : Fin d, (φ j.val + φ (j.val + 1))) = φ 0 + φ d := by
        have hsub_add : ∀ x : ZMod 2, x + x = 0 := fun x => by rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
        have hstep : ∀ n : ℕ, (∑ j : Fin n, (φ j.val + φ (j.val + 1))) = φ 0 + φ n := by
          intro n; induction n with
          | zero => simp; exact (hsub_add (φ 0)).symm
          | succ n ih =>
            rw [Fin.sum_univ_castSucc]
            change (∑ i : Fin n, (φ i.val + φ (i.val + 1))) + (φ n + φ (n + 1)) = φ 0 + φ (n + 1)
            rw [ih, add_assoc, ← add_assoc (φ n) (φ n), hsub_add (φ n), zero_add]
        exact hstep d
      change (∑ j : Fin d, (φ j.val + φ (j.val + 1))) = _
      rw [htel]
      have h0 : φ 0 = if v = cycV a then (1 : ZMod 2) else 0 := by
        dsimp [φ]
        have hfin0 : (⟨a.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = a :=
          Fin.ext (Nat.mod_eq_of_lt a.isLt)
        by_cases hc : v = cycV a
        · have h1 : cycV ⟨a.val % k, Nat.mod_lt _ (by omega)⟩ = v := by rw [hfin0, hc]
          simp [h1, hc]
        · have h1 : cycV ⟨a.val % k, Nat.mod_lt _ (by omega)⟩ ≠ v := by rw [hfin0]; exact Ne.symm hc
          simp [h1, hc]
      have hd_eq : φ d = if v = cycV b then (1 : ZMod 2) else 0 := by
        dsimp [φ]
        have hmod : (a.val + d) % k = b.val := by
          by_cases hab' : a.val ≤ b.val
          · have hm1 : d = b.val - a.val := by
              dsimp [d]; rw [show b.val + k - a.val = (b.val - a.val) + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm1, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
          · have hm2 : d = b.val + k - a.val := by
              dsimp [d]; rw [Nat.mod_eq_of_lt (by omega)]
            rw [hm2, show a.val + (b.val + k - a.val) = b.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
        have hfin : (⟨(a.val + d) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = b := Fin.ext hmod
        rw [hfin]
        by_cases hc : v = cycV b
        · simp [hc]
        · simp [hc, Ne.symm hc]
      rw [h0, hd_eq]
    rw [hsplit, hP_bnd v, harc_bnd]
    rcases zmod2_eq_zero_or_one ((if v = cycV a then 1 else 0) + (if v = cycV b then 1 else 0)) with hx | hx <;>
      simp [hx] <;> decide
  · simp only [g, F, Finset.mem_image, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not]
    constructor <;> rintro (hP | ⟨j, hj⟩)
    · exact Or.inl hP
    · exact Or.inr ⟨j, hj.symm⟩
    · exact Or.inl hP
    · exact Or.inr ⟨j, hj.symm⟩

lemma shortest_cycle_bound {n m k : ℕ} (t h : Fin m → Fin n) (hk : 3 ≤ k)
    (hgirth : GirthGe' k t h)
    (cycV : Fin k → Fin n) (cycE : Fin k → Fin m)
    (hcycE_inj : Function.Injective cycE)
    (hcyc_adj : ∀ i : Fin k,
      (t (cycE i) = cycV (Prev' k i) ∧ h (cycE i) = cycV i) ∨
      (t (cycE i) = cycV i ∧ h (cycE i) = cycV (Prev' k i)))
    (a b : Fin k) (hab : a ≠ b)
    (P : Finset (Fin m)) (hP_ne : P.Nonempty) (hP_disj : ∀ j : Fin k, cycE j ∉ P)
    (hP_bnd : ∀ v : Fin n,
      (∑ e ∈ P, ((if t e = v then (1 : ZMod 2) else 0) + (if h e = v then 1 else 0))) =
      (if v = cycV a then 1 else 0) + (if v = cycV b then 1 else 0)) :
    k ≤ P.card + min ((b.val + k - a.val) % k) ((a.val + k - b.val) % k) := by
  have hd12 := nat_le_sum_lt_of_ne a b hab
  have hcase : ∀ (x y : Fin k) (hxy : x ≠ y),
      (∀ v : Fin n,
        (∑ e ∈ P, ((if t e = v then (1 : ZMod 2) else 0) + (if h e = v then 1 else 0))) =
        (if v = cycV x then 1 else 0) + (if v = cycV y then 1 else 0)) →
      k ≤ P.card + (y.val + k - x.val) % k := by
    intro x y hxy hpb
    obtain ⟨g, hcirc, hsupp⟩ := cycle_arc_circ2 t h hk cycV cycE hcycE_inj hcyc_adj x y hxy P hP_disj hpb
    rcases hP_ne with ⟨e0, he0⟩
    have hge := hgirth g hcirc ⟨e0, (hsupp e0).mpr (Or.inl he0)⟩
    let d := (y.val + k - x.val) % k
    let arcIdx : Fin d → Fin k := fun j => ⟨(x.val + j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let F := Finset.univ.image (fun j : Fin d => cycE (arcIdx j))
    have hsub : (Finset.univ.filter fun e => g e ≠ 0) ⊆ P ∪ F := by
      intro e he
      rcases (hsupp e).mp (Finset.mem_filter.mp he).2 with hP | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ hP
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le P F)
    have hF_le : F.card ≤ d := (Finset.card_image_le).trans (by simp)
    omega
  have h1 := hcase a b hab hP_bnd
  have h2 := hcase b a hab.symm (fun v => by rw [hP_bnd v, add_comm])
  rcases le_total ((b.val + k - a.val) % k) ((a.val + k - b.val) % k) with hle | hle
  · rw [min_eq_left hle]; exact h1
  · rw [min_eq_right hle]; exact h2

theorem extract_shortest_cycle {n m k : ℕ} (t h : Fin m → Fin n)
    (hk5 : 5 ≤ k) (hcu : Cubic' t h)
    (hgirth : GirthGe' k t h) (hng : ¬ GirthGe' (k + 1) t h) :
    ∃ (S : Finset (Fin n)) (Eg : Finset (Fin m))
      (cycV : Fin k ≃ ↥S) (cycE : Fin k ≃ ↥Eg)
      (cutE : Fin k ≃ ↥(Cut' t h S)) (attT : Fin k → ↥(Finset.univ \ S)),
      S.card = k ∧ Eg.card = k ∧
      (Finset.univ.filter fun e : Fin m => t e ∈ S ∧ h e ∈ S) = Eg ∧
      (Cut' t h S).card = k ∧
      (∀ i : Fin k,
        (t (cycE i).1 = (cycV (Prev' k i)).1 ∧ h (cycE i).1 = (cycV i).1) ∨
        (t (cycE i).1 = (cycV i).1 ∧ h (cycE i).1 = (cycV (Prev' k i)).1)) ∧
      (∀ i : Fin k,
        (t (cutE i).1 = (cycV i).1 ∧ h (cutE i).1 = (attT i).1) ∨
        (t (cutE i).1 = (attT i).1 ∧ h (cutE i).1 = (cycV i).1)) := by
  dsimp only [GirthGe'] at hng hgirth
  push Not at hng
  obtain ⟨g, hcirc, ⟨e_init, hge_init⟩, hlt⟩ := hng
  let Eg := Finset.univ.filter (fun e : Fin m => g e ≠ 0)
  have hEg_card : Eg.card = k := by
    have hge := hgirth g hcirc ⟨e_init, hge_init⟩
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hge
  let S := (Eg.image t) ∪ (Eg.image h)
  have hnoloop := no_loop_of_girth t h (by omega) hgirth
  have hnopar := no_parallel_of_girth t h (by omega) hgirth
  have hdeg_Eg : ∀ v ∈ S, (Eg.filter fun e => t e = v).card + (Eg.filter fun e => h e = v).card = 2 := by
    intro v hv
    have hev : Even ((Eg.filter fun e => t e = v).card + (Eg.filter fun e => h e = v).card) := by
      have hc := hcirc v
      have hg_val : ∀ e : Fin m, g e = if g e ≠ 0 then (1 : ZMod 2) else 0 := fun e => by
        rcases zmod2_eq_zero_or_one (g e) with hg | hg <;> simp [hg]
      have h1 : (∑ e : Fin m, if t e = v then g e else 0) = ((Eg.filter fun e => t e = v).card : ZMod 2) := by
        rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        have hsub : (∑ e ∈ (Finset.univ : Finset (Fin m)), if t e = v then g e else 0) =
            ∑ e ∈ Eg, if t e = v then g e else 0 := by
          rw [← Finset.sum_subset (f := fun e => if t e = v then g e else 0)
            (Finset.subset_univ Eg) fun e _ he => by
              simp only [Eg, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he; simp [he]]
        change (∑ e ∈ (Finset.univ : Finset (Fin m)), if t e = v then g e else 0) = _
        rw [hsub]; refine Finset.sum_congr rfl fun e he => ?_
        have hge : g e ≠ 0 := (Finset.mem_filter.mp he).2
        rw [hg_val e]; by_cases ht : t e = v <;> simp [ht, hge]
      have h2' : (∑ e : Fin m, if h e = v then g e else 0) = ((Eg.filter fun e => h e = v).card : ZMod 2) := by
        rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        have hsub : (∑ e ∈ (Finset.univ : Finset (Fin m)), if h e = v then g e else 0) =
            ∑ e ∈ Eg, if h e = v then g e else 0 := by
          rw [← Finset.sum_subset (f := fun e => if h e = v then g e else 0)
            (Finset.subset_univ Eg) fun e _ he => by
              simp only [Eg, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he; simp [he]]
        change (∑ e ∈ (Finset.univ : Finset (Fin m)), if h e = v then g e else 0) = _
        rw [hsub]; refine Finset.sum_congr rfl fun e he => ?_
        have hge : g e ≠ 0 := (Finset.mem_filter.mp he).2
        rw [hg_val e]; by_cases hh : h e = v <;> simp [hh, hge]
      have hsum2 : (∑ e : Fin m, ((if t e = v then g e else 0) + (if h e = v then g e else 0))) =
          (((Eg.filter fun e => t e = v).card + (Eg.filter fun e => h e = v).card : ℕ) : ZMod 2) := by
        rw [Finset.sum_add_distrib, h1, h2', ← Nat.cast_add]
      rw [hsum2, ZMod.natCast_eq_zero_iff] at hc
      rcases hc with ⟨q, hq⟩; exact ⟨q, by omega⟩
    have hpos : 0 < (Eg.filter fun e => t e = v).card + (Eg.filter fun e => h e = v).card := by
      simp only [S, Finset.mem_union, Finset.mem_image] at hv
      rcases hv with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · have hp : 0 < (Eg.filter fun x => t x = t e).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
        omega
      · have hp : 0 < (Eg.filter fun x => h x = h e).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
        omega
    have hle3 : (Eg.filter fun e => t e = v).card + (Eg.filter fun e => h e = v).card ≤ 3 := by
      have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => t e = v) (Finset.subset_univ Eg))
      have h2' := Finset.card_le_card (Finset.filter_subset_filter (fun e => h e = v) (Finset.subset_univ Eg))
      have hdv := hcu v; unfold Deg' at hdv; omega
    rcases hev with ⟨q, hq⟩; omega
  have hS_card : S.card = k := by
    have hsum : ∑ v ∈ S, ((Eg.filter fun e => t e = v).card + (Eg.filter fun e => h e = v).card) = 2 * S.card := by
      rw [Finset.sum_congr rfl fun v hv => hdeg_Eg v hv]; simp [mul_comm]
    have hsum_e : ∑ v ∈ S, ((Eg.filter fun e => t e = v).card + (Eg.filter fun e => h e = v).card) = 2 * Eg.card := by
      simp only [Finset.sum_add_distrib, Finset.card_filter]
      have ht : (∑ v ∈ S, ∑ e ∈ Eg, if t e = v then 1 else 0) = Eg.card := by
        rw [Finset.sum_comm]
        have : ∀ e ∈ Eg, (∑ v ∈ S, if t e = v then 1 else 0) = 1 := fun e he => by
          have hmem : t e ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem t he))
          simp [Finset.sum_ite_eq_of_mem _ _ _ hmem]
        rw [Finset.sum_congr rfl this]; simp
      have hh : (∑ v ∈ S, ∑ e ∈ Eg, if h e = v then 1 else 0) = Eg.card := by
        rw [Finset.sum_comm]
        have : ∀ e ∈ Eg, (∑ v ∈ S, if h e = v then 1 else 0) = 1 := fun e he => by
          have hmem : h e ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem h he))
          simp [Finset.sum_ite_eq_of_mem _ _ _ hmem]
        rw [Finset.sum_congr rfl this]; simp
      omega
    omega
  have hInc_card : ∀ v ∈ S, (Eg.filter fun e => t e = v ∨ h e = v).card = 2 := by
    intro v hv
    have hdisj : Disjoint (Eg.filter fun e => t e = v) (Eg.filter fun e => h e = v) := by
      rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_filter] at h1 h2
      exact hnoloop e (h1.2.trans h2.2.symm)
    have heq : Eg.filter (fun e => t e = v ∨ h e = v) = (Eg.filter fun e => t e = v) ∪ (Eg.filter fun e => h e = v) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    rw [heq, Finset.card_union_of_disjoint hdisj]
    exact hdeg_Eg v hv
  let v0 := t e_init
  have hv0S : v0 ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem t (by simp [Eg, hge_init]))
  have he0Eg : e_init ∈ Eg := by simp [Eg, hge_init]
  let otherV : Fin n → Fin m → Fin n := fun v e => if t e = v then h e else t e
  have hotherV : ∀ v e, e ∈ Eg → (t e = v ∨ h e = v) →
      otherV v e ∈ S ∧ otherV v e ≠ v ∧
      ((t e = v ∧ h e = otherV v e) ∨ (t e = otherV v e ∧ h e = v)) := by
    intro v e he hor
    rcases hor with ht | hh
    · refine ⟨?_, ?_, Or.inl ⟨ht, by simp [otherV, ht]⟩⟩
      · have hmem : h e ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem h he))
        simpa [otherV, ht] using hmem
      · dsimp [otherV]; rw [if_pos ht]; exact fun hh => hnoloop e (ht.trans hh.symm)
    · have hnt : t e ≠ v := fun h => hnoloop e (h.trans hh.symm)
      refine ⟨?_, ?_, Or.inr ⟨by simp [otherV, hnt], hh⟩⟩
      · have hmem : t e ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem t he))
        simpa [otherV, hnt] using hmem
      · dsimp [otherV]; rw [if_neg hnt]; exact hnt
  let nextE : Fin n → Fin m → Fin m := fun v e =>
    if hex : ∃ e' ∈ Eg, e' ≠ e ∧ (t e' = v ∨ h e' = v) then Classical.choose hex else e
  have hnextE : ∀ v e, v ∈ S → e ∈ Eg → (t e = v ∨ h e = v) →
      nextE v e ∈ Eg ∧ nextE v e ≠ e ∧ (t (nextE v e) = v ∨ h (nextE v e) = v) := by
    intro v e hv he hor
    have hex : ∃ e' ∈ Eg, e' ≠ e ∧ (t e' = v ∨ h e' = v) := by
      have hc2 := hInc_card v hv
      have hmem : e ∈ Eg.filter (fun e' => t e' = v ∨ h e' = v) := Finset.mem_filter.mpr ⟨he, hor⟩
      have hpos : 0 < ((Eg.filter (fun e' => t e' = v ∨ h e' = v)).erase e).card := by
        rw [Finset.card_erase_of_mem hmem, hc2]; decide
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, Finset.mem_filter] at he'
      exact ⟨e', he'.2.1, he'.1, he'.2.2⟩
    dsimp [nextE]; rw [dif_pos hex]
    exact Classical.choose_spec hex
  let step : Fin n × Fin m → Fin n × Fin m := fun p =>
    let v' := otherV p.1 p.2
    (v', nextE v' p.2)
  let seq : ℕ → Fin n × Fin m := fun r => Nat.iterate step r (v0, e_init)
  have hseq_succ : ∀ r : ℕ, seq (r + 1) = step (seq r) := fun r =>
    Function.iterate_succ_apply' step r (v0, e_init)
  have hseq_prop : ∀ r : ℕ, (seq r).1 ∈ S ∧ (seq r).2 ∈ Eg ∧
      (t (seq r).2 = (seq r).1 ∨ h (seq r).2 = (seq r).1) := by
    intro r; induction r with
    | zero => exact ⟨hv0S, he0Eg, Or.inl rfl⟩
    | succ r ih =>
      rcases ih with ⟨_, he, hor⟩
      rw [hseq_succ r]
      dsimp only [step]
      have hov := hotherV (seq r).1 (seq r).2 he hor
      have hn := hnextE _ (seq r).2 hov.1 he (by rcases hov.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1)
      exact ⟨hov.1, hn.1, hn.2.2⟩
  have hseq_adj : ∀ r : ℕ,
      (t (seq r).2 = (seq r).1 ∧ h (seq r).2 = (seq (r + 1)).1) ∨
      (t (seq r).2 = (seq (r + 1)).1 ∧ h (seq r).2 = (seq r).1) := by
    intro r
    rw [hseq_succ r]
    exact (hotherV (seq r).1 (seq r).2 (hseq_prop r).2.1 (hseq_prop r).2.2).2.2
  have hseq_ene : ∀ r : ℕ, (seq (r + 1)).2 ≠ (seq r).2 := fun r => by
    rw [hseq_succ r]
    exact (hnextE _ (seq r).2 (hotherV (seq r).1 (seq r).2 (hseq_prop r).2.1 (hseq_prop r).2.2).1
      (hseq_prop r).2.1 (by
        have ha := hseq_adj r
        rw [hseq_succ r] at ha
        rcases ha with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr h2
        · exact Or.inl h1)).2.1
  have hex_rep : ∃ b : ℕ, b ≤ k ∧ ∃ a : ℕ, a < b ∧ (seq a).1 = (seq b).1 := by
    let f : Fin (k + 1) → ↥S := fun r => ⟨(seq r.1).1, (hseq_prop r.1).1⟩
    have hcard : Fintype.card ↥S < Fintype.card (Fin (k + 1)) := by
      rw [Fintype.card_coe, hS_card, Fintype.card_fin]; omega
    obtain ⟨r1, r2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hv := congrArg Subtype.val heq
    have hne' : r1.1 ≠ r2.1 := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨r2.1, Nat.le_of_lt_succ r2.isLt, r1.1, hlt, hv⟩
    · exact ⟨r1.1, Nat.le_of_lt_succ r1.isLt, r2.1, hgt, hv.symm⟩
  classical
  let b0 := Nat.find hex_rep
  have hb_spec : b0 ≤ k ∧ ∃ a < b0, (seq a).1 = (seq b0).1 := Nat.find_spec hex_rep
  have hb_le : b0 ≤ k := hb_spec.1
  obtain ⟨a0, hab, hVab⟩ := hb_spec.2
  have hdistV : ∀ i j, a0 ≤ i → i < j → j < b0 → (seq i).1 ≠ (seq j).1 := by
    intro i j _ hij hjb heq
    exact Nat.find_min hex_rep hjb ⟨by omega, i, hij, heq⟩
  have hdistE : ∀ i j, a0 ≤ i → i < j → j < b0 → (seq i).2 ≠ (seq j).2 := by
    intro i j hai hij hjb heq
    have h1 := hseq_adj i
    have h2 := hseq_adj j
    rw [heq] at h1
    rcases h1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases h2 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact hdistV i j hai hij hjb (ha1.symm.trans hb1)
    · by_cases heq1 : i + 1 = j
      · subst heq1; exact hseq_ene i heq.symm
      · exact hdistV (i + 1) j (by omega) (by omega) hjb (ha2.symm.trans hb2)
    · by_cases heq1 : i + 1 = j
      · subst heq1; exact hseq_ene i heq.symm
      · exact hdistV (i + 1) j (by omega) (by omega) hjb (ha1.symm.trans hb1)
    · exact hdistV i j hai hij hjb (ha2.symm.trans hb2)
  have hba_ge3 : 3 ≤ b0 - a0 := by
    have hba_ne1 : b0 - a0 ≠ 1 := by
      intro h1
      have hbe : b0 = a0 + 1 := by omega
      have hv_eq : (seq (a0 + 1)).1 = (seq a0).1 := by rw [← hbe, hVab]
      rcases hseq_adj a0 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · exact hnoloop (seq a0).2 (ha1.trans (ha2.trans hv_eq).symm)
      · exact hnoloop (seq a0).2 ((ha1.trans hv_eq).trans ha2.symm)
    have hba_ne2 : b0 - a0 ≠ 2 := by
      intro h2
      have hbe : b0 = a0 + 2 := by omega
      have hne := hseq_ene a0
      have ha_e := hseq_adj a0
      have ha1_e := hseq_adj (a0 + 1)
      have hv_eq : (seq (a0 + 2)).1 = (seq a0).1 := by rw [← hbe, hVab]
      rw [hv_eq] at ha1_e
      apply hnopar (seq a0).2 (seq (a0 + 1)).2 hne.symm
      rcases ha_e with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> rcases ha1_e with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · right; exact ⟨h1.trans h4.symm, h2'.trans h3.symm⟩
      · left; exact ⟨h1.trans h3.symm, h2'.trans h4.symm⟩
      · left; exact ⟨h1.trans h3.symm, h2'.trans h4.symm⟩
      · right; exact ⟨h1.trans h4.symm, h2'.trans h3.symm⟩
    omega
  let subEdges : Finset (Fin m) := (Finset.Ico a0 b0).image (fun r => (seq r).2)
  let gsub : Fin m → ZMod 2 := fun e => if e ∈ subEdges then 1 else 0
  have hgsub_circ : Circ2' t h gsub := fun v => by
    have hbij : (∑ e : Fin m, ((if t e = v then gsub e else 0) + (if h e = v then gsub e else 0))) =
        ∑ r ∈ Finset.Ico a0 b0, ((if t (seq r).2 = v then (1 : ZMod 2) else 0) +
          (if h (seq r).2 = v then 1 else 0)) := by
      rw [← Finset.sum_subset (f := fun e : Fin m => (if t e = v then gsub e else 0) + (if h e = v then gsub e else 0))
        (Finset.subset_univ subEdges) fun e _ he => by simp [gsub, he]]
      rw [Finset.sum_image (fun r1 hr1 r2 hr2 heq => by
        rw [Finset.mem_coe, Finset.mem_Ico] at hr1 hr2
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hdistE r1 r2 hr1.1 hlt hr2.2 heq
        · exact hdistE r2 r1 hr2.1 hgt hr1.2 heq.symm)]
      refine Finset.sum_congr rfl fun r hr => by
        have hm : (seq r).2 ∈ subEdges := Finset.mem_image_of_mem _ hr
        simp [gsub, hm]
    have hterm : ∀ r : ℕ, ((if t (seq r).2 = v then (1 : ZMod 2) else 0) +
        (if h (seq r).2 = v then 1 else 0)) =
        (if (seq r).1 = v then (1 : ZMod 2) else 0) + (if (seq (r + 1)).1 = v then 1 else 0) := fun r => by
      rcases hseq_adj r with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    rw [hbij]
    have hsum_ico : ∀ d : ℕ, (∑ r ∈ Finset.Ico a0 (a0 + d),
        ((if t (seq r).2 = v then (1 : ZMod 2) else 0) + (if h (seq r).2 = v then 1 else 0))) =
        (if (seq a0).1 = v then (1 : ZMod 2) else 0) + (if (seq (a0 + d)).1 = v then 1 else 0) := by
      intro d; induction d with
      | zero => simp; by_cases h0 : (seq a0).1 = v <;> simp [h0] <;> decide
      | succ d ih =>
        rw [show a0 + (d + 1) = (a0 + d) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih, hterm (a0 + d)]
        rcases zmod2_eq_zero_or_one (if (seq (a0 + d)).1 = v then (1 : ZMod 2) else 0) with hx | hx <;>
          rcases zmod2_eq_zero_or_one (if (seq a0).1 = v then (1 : ZMod 2) else 0) with hy | hy <;>
          rcases zmod2_eq_zero_or_one (if (seq (a0 + d + 1)).1 = v then (1 : ZMod 2) else 0) with hz | hz <;>
          simp [hx, hy, hz] <;> decide
    have hsum_ab := hsum_ico (b0 - a0)
    rw [show a0 + (b0 - a0) = b0 by omega, hVab] at hsum_ab
    rw [hsum_ab]
    by_cases hv : (seq b0).1 = v <;> simp [hv] <;> decide
  have hsub_ge := hgirth gsub hgsub_circ ⟨(seq a0).2, by
    have hm : (seq a0).2 ∈ subEdges := Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    simp [gsub, hm]⟩
  have hsub_le : (Finset.univ.filter fun e : Fin m => gsub e ≠ 0).card ≤ b0 - a0 := by
    have hsub2 : (Finset.univ.filter fun e : Fin m => gsub e ≠ 0) ⊆ subEdges := by
      intro e he; simp only [Finset.mem_filter, gsub] at he; by_contra hn; simp [hn] at he
    have hle1 := (Finset.card_le_card hsub2).trans (Finset.card_image_le)
    rwa [Nat.card_Ico] at hle1
  have ha0 : a0 = 0 := by omega
  have hbk : b0 = k := by omega
  have hVab' : (seq 0).1 = (seq k).1 := by rw [← ha0, hVab, hbk]
  have hdistV' : ∀ i j, i < j → j < k → (seq i).1 ≠ (seq j).1 := fun i j hij hjk =>
    hdistV i j (by omega) hij (by omega)
  have hdistE' : ∀ i j, i < j → j < k → (seq i).2 ≠ (seq j).2 := fun i j hij hjk =>
    hdistE i j (by omega) hij (by omega)
  let cycV_fn : Fin k → ↥S := fun i => ⟨(seq i.1).1, (hseq_prop i.1).1⟩
  have hcycV_inj : Function.Injective cycV_fn := by
    intro i j heq
    by_contra hne
    have hv := congrArg Subtype.val heq
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact hdistV' i.1 j.1 hlt j.isLt hv
    · exact hdistV' j.1 i.1 hgt i.isLt hv.symm
  let cycV : Fin k ≃ ↥S := Equiv.ofBijective cycV_fn
    ((Fintype.bijective_iff_injective_and_card cycV_fn).mpr ⟨hcycV_inj, by rw [Fintype.card_fin, Fintype.card_coe, hS_card]⟩)
  let cycE_fn : Fin k → ↥Eg := fun i => ⟨(seq (Prev' k i).1).2, (hseq_prop (Prev' k i).1).2.1⟩
  have hcycE_inj : Function.Injective cycE_fn := by
    intro i j heq
    have hv := congrArg Subtype.val heq
    by_contra hne
    have hpne : (Prev' k i).1 ≠ (Prev' k j).1 := by
      intro heq'
      apply hne
      have hprev_val : ∀ x : Fin k, (Prev' k x).1 = if x.1 = 0 then k - 1 else x.1 - 1 := fun x => by
        dsimp [Prev']
        by_cases hx0 : x.1 = 0
        · rw [if_pos hx0, hx0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hx0, show x.1 + k - 1 = (x.1 - 1) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hprev_val i, hprev_val j] at heq'
      have hi := i.isLt
      have hj := j.isLt
      have : i.1 = j.1 := by split_ifs at heq' <;> omega
      exact Fin.ext this
    rcases Nat.lt_or_gt_of_ne hpne with hlt | hgt
    · exact hdistE' _ _ hlt (Prev' k j).isLt hv
    · exact hdistE' _ _ hgt (Prev' k i).isLt hv.symm
  let cycE : Fin k ≃ ↥Eg := Equiv.ofBijective cycE_fn
    ((Fintype.bijective_iff_injective_and_card cycE_fn).mpr ⟨hcycE_inj, by rw [Fintype.card_fin, Fintype.card_coe, hEg_card]⟩)
  have hcyc_adj : ∀ i : Fin k,
      (t (cycE i).1 = (cycV (Prev' k i)).1 ∧ h (cycE i).1 = (cycV i).1) ∨
      (t (cycE i).1 = (cycV i).1 ∧ h (cycE i).1 = (cycV (Prev' k i)).1) := by
    intro i
    have hadj := hseq_adj (Prev' k i).1
    have hsucc : (seq ((Prev' k i).1 + 1)).1 = (cycV i).1 := by
      dsimp [cycV, cycV_fn, Prev']
      by_cases hi0 : i.1 = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega), show k - 1 + 1 = k by omega, ← hVab']
      · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show i.1 - 1 + 1 = i.1 by omega]
    rw [hsucc] at hadj
    exact hadj
  have hEint_eq : Finset.univ.filter (fun e : Fin m => t e ∈ S ∧ h e ∈ S) = Eg := by
    apply Finset.eq_of_subset_of_card_le _ (by
      rw [hEg_card]
      have hsub : Eg ⊆ Finset.univ.filter (fun e : Fin m => t e ∈ S ∧ h e ∈ S) := by
        intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem t he),
               Finset.mem_union_right _ (Finset.mem_image_of_mem h he)⟩
      rw [← hEg_card]; exact Finset.card_le_card hsub)
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_contra heEg
    obtain ⟨ia, hia⟩ := cycV.surjective ⟨t e, he.1⟩
    obtain ⟨ib, hib⟩ := cycV.surjective ⟨h e, he.2⟩
    have hiab : ia ≠ ib := fun heq => hnoloop e (by
      have := congrArg (fun x => (cycV x).1) heq; rw [hia, hib] at this; exact this)
    have hP_disj : ∀ j : Fin k, (cycE j).1 ∉ ({e} : Finset (Fin m)) := fun j hmem => by
      rw [Finset.mem_singleton] at hmem; exact heEg (hmem ▸ (cycE j).2)
    have hP_bnd : ∀ v : Fin n,
        (∑ e' ∈ ({e} : Finset (Fin m)), ((if t e' = v then (1 : ZMod 2) else 0) + (if h e' = v then 1 else 0))) =
        (if v = (cycV ia).1 then 1 else 0) + (if v = (cycV ib).1 then 1 else 0) := fun v => by
      rw [Finset.sum_singleton, congrArg Subtype.val hia, congrArg Subtype.val hib]
      congr 1 <;> exact if_congr eq_comm rfl rfl
    have hbd := shortest_cycle_bound t h (by omega) hgirth (fun i => (cycV i).1) (fun i => (cycE i).1)
      (fun i j heq => cycE.injective (Subtype.ext heq)) hcyc_adj ia ib hiab {e} (Finset.singleton_nonempty e)
      hP_disj hP_bnd
    rw [Finset.card_singleton] at hbd
    have hd12 := nat_le_sum_lt_of_ne ia ib hiab
    omega
  have hCut_card : (Cut' t h S).card = k := by
    have hs := sum_deg_eq_cut_add_two_internal t h S
    have hsum : ∑ v ∈ S, Deg' t h v = 3 * k := by
      rw [Finset.sum_congr rfl fun v _ => hcu v]; simp [Finset.sum_const, smul_eq_mul, hS_card, mul_comm]
    rw [hsum, hEint_eq, hEg_card] at hs
    omega
  have hex_cut_unique : ∀ i : Fin k, ∃! e : Fin m, e ∈ Cut' t h S ∧ (t e = (cycV i).1 ∨ h e = (cycV i).1) := by
    intro i
    let v := (cycV i).1
    have hvS : v ∈ S := (cycV i).2
    let IncV := Finset.univ.filter (fun e : Fin m => t e = v ∨ h e = v)
    have hIncV_card : IncV.card = 3 := by
      have hdisj : Disjoint (Finset.univ.filter fun e : Fin m => t e = v)
          (Finset.univ.filter fun e : Fin m => h e = v) := by
        rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_filter] at h1 h2
        exact hnoloop e (h1.2.trans h2.2.symm)
      have heq : IncV = (Finset.univ.filter fun e : Fin m => t e = v) ∪
          (Finset.univ.filter fun e : Fin m => h e = v) := by ext e; simp [IncV]
      rw [heq, Finset.card_union_of_disjoint hdisj]; exact hcu v
    let IncEg := Eg.filter (fun e : Fin m => t e = v ∨ h e = v)
    have hIncEg_sub : IncEg ⊆ IncV := fun e he => by
      simp only [IncEg, IncV, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.2
    have hDiff_card : (IncV \ IncEg).card = 1 := by
      rw [Finset.card_sdiff]
      have hint : IncEg ∩ IncV = IncEg := Finset.inter_eq_left.mpr hIncEg_sub
      rw [hint, hIncV_card, hInc_card v hvS]
    obtain ⟨ec, hec⟩ := Finset.card_eq_one.mp hDiff_card
    have hec_mem : ec ∈ IncV \ IncEg := by rw [hec]; exact Finset.mem_singleton_self ec
    rw [Finset.mem_sdiff] at hec_mem
    have hec_inc : t ec = v ∨ h ec = v := (Finset.mem_filter.mp hec_mem.1).2
    have hec_not_int : ¬ (t ec ∈ S ∧ h ec ∈ S) := fun hboth =>
      hec_mem.2 (Finset.mem_filter.mpr ⟨hEint_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth⟩, hec_inc⟩)
    have hec_cut : ec ∈ Cut' t h S := by
      rw [mem_cut']
      rcases hec_inc with ht | hh
      · exact fun hiff => hec_not_int ⟨ht ▸ hvS, hiff.mp (ht ▸ hvS)⟩
      · exact fun hiff => hec_not_int ⟨hiff.mpr (hh ▸ hvS), hh ▸ hvS⟩
    refine ⟨ec, ⟨hec_cut, hec_inc⟩, fun e' ⟨he'c, he'i⟩ => ?_⟩
    have he'_notEg : e' ∉ Eg := fun he'Eg => by
      have hm := (mem_cut' t h S e').mp he'c
      exact hm ⟨fun _ => Finset.mem_union_right _ (Finset.mem_image_of_mem h he'Eg),
        fun _ => Finset.mem_union_left _ (Finset.mem_image_of_mem t he'Eg)⟩
    have he'_in : e' ∈ IncV \ IncEg := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'i⟩,
      fun h => he'_notEg (Finset.mem_filter.mp h).1⟩
    rw [hec, Finset.mem_singleton] at he'_in; exact he'_in
  let ecOf : Fin k → Fin m := fun i => Classical.choose (hex_cut_unique i)
  have ecSpec : ∀ i : Fin k, ecOf i ∈ Cut' t h S ∧ (t (ecOf i) = (cycV i).1 ∨ h (ecOf i) = (cycV i).1) :=
    fun i => (Classical.choose_spec (hex_cut_unique i)).1
  let cutE_fn : Fin k → ↥(Cut' t h S) := fun i => ⟨ecOf i, (ecSpec i).1⟩
  have hcutE_inj : Function.Injective cutE_fn := by
    intro i j heq
    have hv : ecOf i = ecOf j := congrArg Subtype.val heq
    have hci := (ecSpec i).1
    rw [mem_cut'] at hci
    rcases (ecSpec i).2 with hti | hhi <;> rcases (ecSpec j).2 with htj | hhj
    · exact cycV.injective (Subtype.ext (by rw [← hti, hv, htj]))
    · exfalso; exact hci ⟨fun _ => by rw [hv, hhj]; exact (cycV j).2, fun _ => by rw [hti]; exact (cycV i).2⟩
    · exfalso; exact hci ⟨fun _ => by rw [hhi]; exact (cycV i).2, fun _ => by rw [hv, htj]; exact (cycV j).2⟩
    · exact cycV.injective (Subtype.ext (by rw [← hhi, hv, hhj]))
  let cutE : Fin k ≃ ↥(Cut' t h S) := Equiv.ofBijective cutE_fn
    ((Fintype.bijective_iff_injective_and_card cutE_fn).mpr ⟨hcutE_inj, by rw [Fintype.card_fin, Fintype.card_coe, hCut_card]⟩)
  let attT : Fin k → ↥(Finset.univ \ S) := fun i =>
    if hti : t (cutE i).1 = (cycV i).1 then
      ⟨h (cutE i).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hhS =>
        (mem_cut' t h S (cutE i).1).mp (cutE i).2 ⟨fun _ => hhS, fun _ => hti ▸ (cycV i).2⟩⟩⟩
    else
      ⟨t (cutE i).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun htS =>
        (mem_cut' t h S (cutE i).1).mp (cutE i).2 ⟨fun _ => (ecSpec i).2.resolve_left hti ▸ (cycV i).2, fun _ => htS⟩⟩⟩
  refine ⟨S, Eg, cycV, cycE, cutE, attT, hS_card, hEg_card, hEint_eq, hCut_card, hcyc_adj, fun i => ?_⟩
  have hinc : t (cutE i).1 = (cycV i).1 ∨ h (cutE i).1 = (cycV i).1 := (ecSpec i).2
  dsimp only [attT]
  split_ifs with hti
  · left; exact ⟨hti, rfl⟩
  · right; exact ⟨rfl, hinc.resolve_left hti⟩

end Conjectures.FiveFlow.CycleExteriorTreeCapProof
