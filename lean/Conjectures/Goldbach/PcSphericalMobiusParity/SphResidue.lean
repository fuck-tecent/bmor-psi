import Conjectures.Goldbach.PcSphericalMobiusParity.SphRows

open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

def size (d a m v : ℕ) := (m + d - 1 - ((v - a) % d)) / d
def put (d a v n : ℕ) := a + (v-a) % d + d*n
def get (d a w : ℕ) := (w-a)/d
def lens {r} (d a m : ℕ) (z : Row r) :=
  zip2 (fun j => size d a m (z j).1) (fun j => size d a m (z j).2)

variable {d a m v w u : ℕ} {r : ℕ} {z : Row r}
theorem sizes (hd : d = 1 ∨ d = 2) (hm : 4 ≤ m) :
    2 ≤ size d a m v ∧ size d a m v ≤ size d a m w + 1 := by
  unfold size; rcases hd with rfl|rfl <;> omega

theorem put_in (hd : d = 1 ∨ d = 2) (hv : v ∈ Ico a (a+m)) (hu : u < size d a m v) :
    put d a v u ∈ Ico a (a+m) ∧ put d a v u % d = v % d ∧ get d a (put d a v u) = u := by
  rw [mem_Ico] at hv ⊢
  unfold size at hu
  unfold get put
  rcases hd with rfl|rfl <;> omega

theorem get_in (hd : d = 1 ∨ d = 2) (hv : v ∈ Ico a (a+m))
    (hw : w ∈ Ico a (a+m)) (he : w % d = v % d) :
    get d a w < size d a m v ∧ put d a v (get d a w) = w := by
  rw [mem_Ico] at hv hw
  unfold put get size
  rcases hd with rfl|rfl <;> omega

theorem length_ok (hd : d = 1 ∨ d = 2) (hm : 4 ≤ m) (z : Row r) (a : ℕ) :
    (∀ i, 2 ≤ lens d a m z i) ∧ (∀ i j, lens d a m z i ≤ lens d a m z j + 1) := by
  constructor
  · intro i
    obtain ⟨j,rfl|rfl⟩ := ev_od i <;> simp only [lens,zip_ev,zip_od] <;>
      exact (sizes (w := 0) hd hm).1
  · intro i j
    obtain ⟨k,rfl|rfl⟩ := ev_od i <;> obtain ⟨l,rfl|rfl⟩ := ev_od j <;>
      simp only [lens,zip_ev,zip_od] <;> exact (sizes hd hm).2

def pack (d a m : ℕ) (z : Row r) (x : W (2*r)) : Row r :=
  fun j => (put d a (z j).1 (x (ev j)),put d a (z j).2 (size d a m (z j).2-1-x (od j)))

def extract (d a m : ℕ) (z w : Row r) : W (2*r) :=
  zip2 (fun j => get d a (w j).1) (fun j => size d a m (z j).2 - 1 - get d a (w j).2)

theorem cyc_mem {x : W (2*r)} (hx : x ∈ cyc (lens d a m z)) (j : Fin r) :
    x (ev j) < size d a m (z j).1 ∧ x (od j) < size d a m (z j).2 := by
  constructor
  · simpa only [lens,zip_ev] using mem_range.mp (mem.mp hx (ev j))
  · simpa only [lens,zip_od] using mem_range.mp (mem.mp hx (od j))

theorem pack_mem (hd : d = 1 ∨ d = 2) (hz : z ∈ rowset r a m) {x} (hx : x ∈ cyc (lens d a m z)) :
    pack d a m z x ∈ fiber (rowset r a m) (pk d) z ∧ extract d a m z (pack d a m z x) = x := by
  have h (j) := mem_product.mp (mem.mp hz j)
  have h1 (j) := put_in hd (h j).1 (cyc_mem hx j).1
  have h2 (j) := put_in hd (h j).2
    (show size d a m (z j).2-1-x (od j) < size d a m (z j).2 by have := cyc_mem hx j; omega)
  refine ⟨mem_filter.mpr ⟨mem.mpr (fun j => mem_product.mpr ⟨(h1 j).1,(h2 j).1⟩),
    funext fun j => Prod.ext (h1 j).2.1 (h2 j).2.1⟩,?_⟩
  funext i
  obtain ⟨j,rfl|rfl⟩ := ev_od i
  · rw [extract,zip_ev]; exact (h1 j).2.2
  · rw [extract,zip_od]
    dsimp only [pack]
    rw [(h2 j).2.2]
    have := cyc_mem hx j
    omega

theorem extract_mem (hd : d = 1 ∨ d = 2) (hz : z ∈ rowset r a m) {w}
    (hw : w ∈ fiber (rowset r a m) (pk d) z) :
    extract d a m z w ∈ cyc (lens d a m z) ∧ pack d a m z (extract d a m z w) = w := by
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  have h (j) := mem_product.mp (mem.mp hz j)
  have h' (j) := mem_product.mp (mem.mp hw j)
  have h1 (j) := get_in hd (h j).1 (h' j).1 (congrArg Prod.fst (congrFun he j))
  have h2 (j) := get_in hd (h j).2 (h' j).2 (congrArg Prod.snd (congrFun he j))
  constructor
  · refine mem.mpr fun i => mem_range.mpr ?_
    obtain ⟨j,rfl|rfl⟩ := ev_od i
    · rw [extract,lens,zip_ev,zip_ev]; exact (h1 j).1
    · rw [extract,lens,zip_od,zip_od]; have := (h2 j).1; omega
  · funext j
    apply Prod.ext
    · simp only [pack,extract,zip_ev,(h1 j).2]
    · simp only [pack,extract,zip_od]
      rw [show size d a m (z j).2 - 1 - (size d a m (z j).2 - 1 - get d a (w j).2) =
        get d a (w j).2 by have := (h2 j).1; omega,(h2 j).2]

def chart (hd : d = 1 ∨ d = 2) (hz : z ∈ rowset r a m) :
    Chart (fiber (rowset r a m) (pk d) z) (cyc (lens d a m z)) :=
  ⟨pack d a m z,extract d a m z,fun _ h => (pack_mem hd hz h).1,
    fun _ h => (extract_mem hd hz h).1,fun _ h => (extract_mem hd hz h).2,
    fun _ h => (pack_mem hd hz h).2⟩

end CheckDD
