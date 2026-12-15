import Conjectures.Goldbach.PcSphericalMeanSquare.ModelEst

namespace SphMS.SpherePC
noncomputable section
open Finset Function PCDist PCSphere
variable {h : ℕ}

def topD (h : ℕ) := univ.filter (fun i : Fin h => stop h ≤ i.val)

def keyD (x : Plan (Fin h)) := fun i => if i ∈ topD h then x i else 0

def pin (t : Fin h → Finset ℕ) (x : Plan (Fin h)) :=
  fun i => if i ∈ topD h then {x i} else t i

theorem pin_iff {t : Fin h → Finset ℕ} {x y} (hx : x ∈ grid t) :
    y ∈ grid (pin t x) ↔ y ∈ grid t ∧ ∀ i ∈ topD h, y i = x i := by
  constructor
  · intro hy
    constructor
    · refine mem.mpr fun i => ?_
      have hi := mem.mp hy i
      by_cases ht : i ∈ topD h
      · rw [pin,ite_eq_left ht,mem_singleton] at hi
        rw [hi]; exact mem.mp hx i
      · simpa only [pin,ite_eq_right ht] using hi
    · intro i hi
      simpa only [pin,ite_eq_left hi,mem_singleton] using mem.mp hy i
  · rintro ⟨hy,he⟩
    refine mem.mpr fun i => ?_
    by_cases ht : i ∈ topD h
    · simpa only [pin,ite_eq_left ht,mem_singleton] using he i ht
    · simpa only [pin,ite_eq_right ht] using mem.mp hy i

theorem pin_eq {t : Fin h → Finset ℕ} {x} (hx : x ∈ grid t) :
    (grid t).filter (fun y => keyD y = keyD x) = grid (pin t x) := by
  ext y
  rw [mem_filter,pin_iff hx]
  refine and_congr_right fun _ => ⟨fun he i hi => ?_,fun he => ?_⟩
  · simpa [keyD,hi] using congrFun he i
  · funext i; by_cases hi : i ∈ topD h
    · simp [keyD,hi,he i hi]
    · simp [keyD,hi]

theorem pin_ne {t : Fin h → Finset ℕ} {x} (hx : x ∈ grid t) : (grid (pin t x)).Nonempty :=
  ⟨x,(pin_iff hx).mpr ⟨hx,fun _ _ => rfl⟩⟩

namespace Cfg
variable (a : Cfg h)
variable {r s w : Plan (Fin h)}

def spin (A : Finset (Fin h)) (r w : Plan (Fin h)) :=
  fun i => if i ∈ A then a.len r i - 1 - w i else w i

def draw (σ A r w) := a.readD σ (a.spin A r w)
def back (σ A r x) := a.spin A r (a.readD σ x)

theorem dmem {r w} : w ∈ grid (a.mdl.digits r) ↔ ∀ i, w i < a.len r i :=
  mem.trans (forall_congr' (fun _ => mem_range))

theorem spin_mem (A) (hw : w ∈ grid (a.mdl.digits r)) :
    a.spin A r w ∈ grid (a.mdl.digits r) := by
  refine a.dmem.mpr fun i => ?_
  have := a.dmem.mp hw i
  unfold spin; split <;> omega

theorem spin_twice (A) (hw : w ∈ grid (a.mdl.digits r)) : a.spin A r (a.spin A r w) = w := by
  funext i
  have := a.dmem.mp hw i
  unfold spin; split <;> omega

theorem spin_flip (A) (hw : w ∈ grid (a.mdl.digits r)) (i) :
    a.len r i - 1 - a.spin A r w i = a.spin Aᶜ r w i := by
  have := a.dmem.mp hw i
  simp only [spin,mem_compl]
  by_cases hi : i ∈ A <;> simp [hi] <;> omega

theorem draw_mem (σ A) (hw : w ∈ grid (a.mdl.digits r)) :
    a.draw σ A r w ∈ grid (a.span σ r) :=
  mem.mpr fun i => orient_mem _ (a.len_le r i) (a.dmem.mp (a.spin_mem A hw) i)

theorem back_mem (σ A r) {x} (hx : x ∈ grid (a.span σ r)) :
    a.back σ A r x ∈ grid (a.mdl.digits r) :=
  a.spin_mem A (a.dmem.mpr fun i => (orient_back _ (a.len_le r i) (mem.mp hx i)).2)

theorem back_draw (σ A) (hw : w ∈ grid (a.mdl.digits r)) :
    a.back σ A r (a.draw σ A r w) = w := by
  have he : a.readD σ (a.draw σ A r w) = a.spin A r w :=
    funext fun i => orient_inv _ ((a.dmem.mp (a.spin_mem A hw) i).trans_le (a.len_le r i))
  rw [back,he,a.spin_twice A hw]

theorem draw_back (σ A r) {x} (hx : x ∈ grid (a.span σ r)) :
    a.draw σ A r (a.back σ A r x) = x := by
  have he : a.readD σ x ∈ grid (a.mdl.digits r) :=
    a.dmem.mpr fun i => (orient_back _ (a.len_le r i) (mem.mp hx i)).2
  rw [draw,back,a.spin_twice A he]
  exact funext fun i => orient_inv _ (orient_back _ (a.len_le r i) (mem.mp hx i)).1

theorem draw_coord (σ A r) (x y : Plan (Fin h)) (i) (he : x i = y i) :
    a.draw σ A r x i = a.draw σ A r y i := by simp only [draw,readD,spin,he]

theorem back_coord (σ A r) (x y : Plan (Fin h)) (i) (he : x i = y i) :
    a.back σ A r x i = a.back σ A r y i := by simp only [back,readD,spin,he]

theorem span_lt (σ r) {x} (hx : x ∈ grid (a.span σ r)) (i) : x i < a.b :=
  (orient_back _ (a.len_le r i) (mem.mp hx i)).1

theorem span_cell (σ r) (hr : r ∈ grid a.mdl.plans) {x} (hx : x ∈ grid (a.span σ r)) :
    Cell a.b (pin (a.span σ r) x) := by
  intro i
  by_cases hi : i ∈ topD h
  · rw [pin,ite_eq_left hi]
    exact ⟨⟨x i,x i,(Icc_self _).symm,a.span_lt σ r hx i⟩,by simp,
      fun ht => False.elim ((not_lt_of_ge (mem_filter.mp hi).2) ht)⟩
  · rw [pin,ite_eq_right hi]
    let l := start a.b (σ i) (a.len r i)
    have hl := a.len_le r i
    have hp := a.len_pos hr i
    have hu : l + a.len r i ≤ a.b := by unfold l start; split <;> omega
    have hc : (a.span σ r i).card = a.len r i := by simp [span]
    rw [hc]
    refine ⟨⟨l,l + a.len r i - 1,?_,by omega⟩,hp,fun _ => ⟨a.allowed hr i,a.length_lb hr i⟩⟩
    change Ico l (l + a.len r i) = _
    ext j; simp only [mem_Ico,mem_Icc]; omega

theorem pin_draw (σ A) {x} (hx : x ∈ grid (a.mdl.digits r))
    (hw : w ∈ grid (pin (a.mdl.digits r) x)) :
    a.draw σ A r w ∈ grid (pin (a.span σ r) (a.draw σ A r x)) := by
  obtain ⟨hw,he⟩ := (pin_iff hx).mp hw
  exact (pin_iff (a.draw_mem σ A hx)).mpr ⟨a.draw_mem σ A hw,
    fun i hi => a.draw_coord _ _ _ _ _ _ (he i hi)⟩

theorem pin_back (σ A) {x y} (hx : x ∈ grid (a.mdl.digits r))
    (hy : y ∈ grid (pin (a.span σ r) (a.draw σ A r x))) :
    a.back σ A r y ∈ grid (pin (a.mdl.digits r) x) := by
  obtain ⟨hy,he⟩ := (pin_iff (a.draw_mem σ A hx)).mp hy
  refine (pin_iff hx).mpr ⟨a.back_mem σ A _ hy,fun i hi => ?_⟩
  rw [a.back_coord σ A r _ _ i (he i hi),a.back_draw σ A hx]

end Cfg
end
end SphMS.SpherePC
