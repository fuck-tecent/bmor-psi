import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch00
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch01
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch02
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch03
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch04
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch05
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch06
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch07
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch08
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch09
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch10
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch11
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch12
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.CheckBatch13

namespace Zhan62

private theorem rootCheck_0_1_1_1_1_1_1_1_1 : good 53 9 [8, 7, 6, 5, 4, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_1_1_1_1_1_1_1
  · exact rootCheck_0_1_1_1_1_1_1_1_1_2

private theorem rootCheck_0_1_1_1_1_1_1_1_2_1 : good 52 10 [39, 8, 7, 6, 5, 4, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([9, 11, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_0_1_1_1_1_1_1_1_2_1_0
  · exact rootCheck_0_1_1_1_1_1_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_0_1_1_1_1_1_1_1_2 : good 53 39 [8, 7, 6, 5, 4, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_1_1_1_1_1_2_1

private theorem rootCheck_0_1_1_1_1_1_1_1 : good 54 8 [7, 6, 5, 4, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([7, 9, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_1_1_1_1_1_1
  · exact rootCheck_0_1_1_1_1_1_1_1_2

private theorem rootCheck_0_1_1_1_1_1_1 : good 55 7 [6, 5, 4, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([6, 8, 49] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_1_1_1_1_1
  · exact rootCheck_0_1_1_1_1_1_1_2

private theorem rootCheck_0_1_1_1_1_1 : good 56 6 [5, 4, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([5, 7, 48] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_1_1_1_1
  · exact rootCheck_0_1_1_1_1_1_2

private theorem rootCheck_0_1_1_1_1 : good 57 5 [4, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([4, 6, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_1_1_1
  · exact rootCheck_0_1_1_1_1_2

private theorem rootCheck_0_1_1_1 : good 58 4 [3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5, 47] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_1_1
  · exact rootCheck_0_1_1_1_2

private theorem rootCheck_0_1_1_2_1_1_1_1_1 : good 53 9 [8, 7, 6, 5, 38, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_2_1_1_1_1_1_1
  · exact rootCheck_0_1_1_2_1_1_1_1_1_2

private theorem rootCheck_0_1_1_2_1_1_1_1_2_1 : good 52 10 [39, 8, 7, 6, 5, 38, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([9, 11, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_0_1_1_2_1_1_1_1_2_1_0
  · exact rootCheck_0_1_1_2_1_1_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_0_1_1_2_1_1_1_1_2 : good 53 39 [8, 7, 6, 5, 38, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_2_1_1_1_1_2_1

private theorem rootCheck_0_1_1_2_1_1_1_1 : good 54 8 [7, 6, 5, 38, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([7, 9, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_2_1_1_1_1_1
  · exact rootCheck_0_1_1_2_1_1_1_1_2

private theorem rootCheck_0_1_1_2_1_1_1 : good 55 7 [6, 5, 38, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([6, 8, 49] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_2_1_1_1_1
  · exact rootCheck_0_1_1_2_1_1_1_2

private theorem rootCheck_0_1_1_2_1_1 : good 56 6 [5, 38, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([5, 7, 48] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_2_1_1_1
  · exact rootCheck_0_1_1_2_1_1_2

private theorem rootCheck_0_1_1_2_1 : good 57 5 [38, 3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([4, 6, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_0_1_1_2_1_0
  · exact rootCheck_0_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_0_1_1_2 : good 58 38 [3, 2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_2_1

private theorem rootCheck_0_1_1 : good 59 3 [2, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([2, 4, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1_1
  · exact rootCheck_0_1_1_2

private theorem rootCheck_0_1 : good 60 2 [1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 3, 46] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1_1
  · exact rootCheck_0_1_2

private theorem rootCheck_0_2_1 : good 59 18 [37, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_0_2_1_0
  · exact rootCheck_0_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_0_2_2_0_0_0 : good 56 32 [33, 34, 35, 37, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([31, 33, 44] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_0_2_2_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_2_2_0_0_0_2

private theorem rootCheck_0_2_2_0_0 : good 57 33 [34, 35, 37, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([32, 34, 60] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_0_2_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_2_2_0_0_2

private theorem rootCheck_0_2_2_0 : good 58 34 [35, 37, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([33, 35, 61] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_0_2_2_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_2_2_0_2

private theorem rootCheck_0_2_2 : good 59 35 [37, 1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([34, 36, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_0_2_2_0
  · exact rootCheck_0_2_2_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_0_2 : good 60 37 [1, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 18, 35] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_2_1
  · exact rootCheck_0_2_2

private theorem rootCheck_0 : good 61 1 [0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 2, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_0_1
  · exact rootCheck_0_2

private theorem rootCheck_1_1_0_2_1 : good 57 18 [37, 1, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_1_1_0_2_1_0
  · exact rootCheck_1_1_0_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_1_1_0_2_2_0_0_0 : good 54 32 [33, 34, 35, 37, 1, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([31, 33, 44] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_1_1_0_2_2_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_0_2_2_0_0_0_2

private theorem rootCheck_1_1_0_2_2_0_0 : good 55 33 [34, 35, 37, 1, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([32, 34, 60] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_1_1_0_2_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_0_2_2_0_0_2

private theorem rootCheck_1_1_0_2_2_0 : good 56 34 [35, 37, 1, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([33, 35, 61] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_1_1_0_2_2_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_0_2_2_0_2

private theorem rootCheck_1_1_0_2_2 : good 57 35 [37, 1, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([34, 36, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_1_1_0_2_2_0
  · exact rootCheck_1_1_0_2_2_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_1_1_0_2 : good 58 37 [1, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 18, 35] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_0_2_1
  · exact rootCheck_1_1_0_2_2

private theorem rootCheck_1_1_0 : good 59 1 [2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 2, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_0_2

private theorem rootCheck_1_1_1_1_1_1_1_1_1 : good 53 9 [8, 7, 6, 5, 4, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_1_1_1_1_1_1_1
  · exact rootCheck_1_1_1_1_1_1_1_1_1_2

private theorem rootCheck_1_1_1_1_1_1_1_1_2_1 : good 52 10 [39, 8, 7, 6, 5, 4, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([9, 11, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_1_1_1_1_1_1_1_1_2_1_0
  · exact rootCheck_1_1_1_1_1_1_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_1_1_1_1_1_1_1_1_2 : good 53 39 [8, 7, 6, 5, 4, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_1_1_1_1_1_2_1

private theorem rootCheck_1_1_1_1_1_1_1_1 : good 54 8 [7, 6, 5, 4, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([7, 9, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_1_1_1_1_1_1
  · exact rootCheck_1_1_1_1_1_1_1_1_2

private theorem rootCheck_1_1_1_1_1_1_1 : good 55 7 [6, 5, 4, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([6, 8, 49] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_1_1_1_1_1
  · exact rootCheck_1_1_1_1_1_1_1_2

private theorem rootCheck_1_1_1_1_1_1 : good 56 6 [5, 4, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([5, 7, 48] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_1_1_1_1
  · exact rootCheck_1_1_1_1_1_1_2

private theorem rootCheck_1_1_1_1_1 : good 57 5 [4, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([4, 6, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_1_1_1
  · exact rootCheck_1_1_1_1_1_2

private theorem rootCheck_1_1_1_1 : good 58 4 [3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5, 47] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_1_1
  · exact rootCheck_1_1_1_1_2

private theorem rootCheck_1_1_1_2_1_1_1_1_1 : good 53 9 [8, 7, 6, 5, 38, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_2_1_1_1_1_1_1
  · exact rootCheck_1_1_1_2_1_1_1_1_1_2

private theorem rootCheck_1_1_1_2_1_1_1_1_2_1 : good 52 10 [39, 8, 7, 6, 5, 38, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([9, 11, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_1_1_1_2_1_1_1_1_2_1_0
  · exact rootCheck_1_1_1_2_1_1_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_1_1_1_2_1_1_1_1_2 : good 53 39 [8, 7, 6, 5, 38, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_2_1_1_1_1_2_1

private theorem rootCheck_1_1_1_2_1_1_1_1 : good 54 8 [7, 6, 5, 38, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([7, 9, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_2_1_1_1_1_1
  · exact rootCheck_1_1_1_2_1_1_1_1_2

private theorem rootCheck_1_1_1_2_1_1_1 : good 55 7 [6, 5, 38, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([6, 8, 49] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_2_1_1_1_1
  · exact rootCheck_1_1_1_2_1_1_1_2

private theorem rootCheck_1_1_1_2_1_1 : good 56 6 [5, 38, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([5, 7, 48] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_2_1_1_1
  · exact rootCheck_1_1_1_2_1_1_2

private theorem rootCheck_1_1_1_2_1 : good 57 5 [38, 3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([4, 6, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_1_1_1_2_1_0
  · exact rootCheck_1_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_1_1_1_2 : good 58 38 [3, 2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_2_1

private theorem rootCheck_1_1_1 : good 59 3 [2, 46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([2, 4, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1_1_1
  · exact rootCheck_1_1_1_2

private theorem rootCheck_1_1 : good 60 2 [46, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 3, 46] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_1_1_0
  · exact rootCheck_1_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_1 : good 61 46 [0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 2] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_1_1

private theorem rootCheck_2_1_0_0_0_2_2_0_0_0 : good 52 32 [33, 34, 35, 37, 1, 2, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([31, 33, 44] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_0_0_0_2_2_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_0_0_2_2_0_0_0_2

private theorem rootCheck_2_1_0_0_0_2_2_0_0 : good 53 33 [34, 35, 37, 1, 2, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([32, 34, 60] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_0_0_0_2_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_0_0_2_2_0_0_2

private theorem rootCheck_2_1_0_0_0_2_2_0 : good 54 34 [35, 37, 1, 2, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([33, 35, 61] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_0_0_0_2_2_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_0_0_2_2_0_2

private theorem rootCheck_2_1_0_0_0_2_2 : good 55 35 [37, 1, 2, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([34, 36, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_0_0_0_2_2_0
  · exact rootCheck_2_1_0_0_0_2_2_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_2_1_0_0_0_2 : good 56 37 [1, 2, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 18, 35] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_0_0_2_1
  · exact rootCheck_2_1_0_0_0_2_2

private theorem rootCheck_2_1_0_0_0 : good 57 1 [2, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 2, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_0_0_2

private theorem rootCheck_2_1_0_0 : good 58 2 [3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 3, 46] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_0_2

private theorem rootCheck_2_1_0_2_1_1_1_1_1 : good 53 9 [8, 7, 6, 5, 38, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_2_1_1_1_1_1_1
  · exact rootCheck_2_1_0_2_1_1_1_1_1_2

private theorem rootCheck_2_1_0_2_1_1_1_1_2_1 : good 52 10 [39, 8, 7, 6, 5, 38, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([9, 11, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_0_2_1_1_1_1_2_1_0
  · exact rootCheck_2_1_0_2_1_1_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_2_1_0_2_1_1_1_1_2 : good 53 39 [8, 7, 6, 5, 38, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_2_1_1_1_1_2_1

private theorem rootCheck_2_1_0_2_1_1_1_1 : good 54 8 [7, 6, 5, 38, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([7, 9, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_2_1_1_1_1_1
  · exact rootCheck_2_1_0_2_1_1_1_1_2

private theorem rootCheck_2_1_0_2_1_1_1 : good 55 7 [6, 5, 38, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([6, 8, 49] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_2_1_1_1_1
  · exact rootCheck_2_1_0_2_1_1_1_2

private theorem rootCheck_2_1_0_2_1_1 : good 56 6 [5, 38, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([5, 7, 48] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_2_1_1_1
  · exact rootCheck_2_1_0_2_1_1_2

private theorem rootCheck_2_1_0_2_1 : good 57 5 [38, 3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([4, 6, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_2_1_0_2 : good 58 38 [3, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_2_1

private theorem rootCheck_2_1_0 : good 59 3 [4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([2, 4, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_0_2

private theorem rootCheck_2_1_1_1_1_1_1 : good 55 9 [8, 7, 6, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_1_1_1_1_1
  · exact rootCheck_2_1_1_1_1_1_1_2

private theorem rootCheck_2_1_1_1_1_1_2_1 : good 54 10 [39, 8, 7, 6, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([9, 11, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_1_1_1_1_2_1_0
  · exact rootCheck_2_1_1_1_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_2_1_1_1_1_1_2 : good 55 39 [8, 7, 6, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_1_1_1_2_1

private theorem rootCheck_2_1_1_1_1_1 : good 56 8 [7, 6, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([7, 9, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_1_1_1_1
  · exact rootCheck_2_1_1_1_1_1_2

private theorem rootCheck_2_1_1_1_1 : good 57 7 [6, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([6, 8, 49] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_1_1_1
  · exact rootCheck_2_1_1_1_1_2

private theorem rootCheck_2_1_1_1 : good 58 6 [5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([5, 7, 48] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_1_1
  · exact rootCheck_2_1_1_1_2

private theorem rootCheck_2_1_1_2_0_0_0_2_2_0_0_0 : good 50 32 [33, 34, 35, 37, 1, 2, 3, 38, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([31, 33, 44] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_1_2_0_0_0_2_2_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_2_0_0_0_2_2_0_0_0_2

private theorem rootCheck_2_1_1_2_0_0_0_2_2_0_0 : good 51 33 [34, 35, 37, 1, 2, 3, 38, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([32, 34, 60] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_1_2_0_0_0_2_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_2_0_0_0_2_2_0_0_2

private theorem rootCheck_2_1_1_2_0_0_0_2_2_0 : good 52 34 [35, 37, 1, 2, 3, 38, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([33, 35, 61] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_1_2_0_0_0_2_2_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_2_0_0_0_2_2_0_2

private theorem rootCheck_2_1_1_2_0_0_0_2_2 : good 53 35 [37, 1, 2, 3, 38, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([34, 36, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_1_2_0_0_0_2_2_0
  · exact rootCheck_2_1_1_2_0_0_0_2_2_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_2_1_1_2_0_0_0_2 : good 54 37 [1, 2, 3, 38, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 18, 35] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_2_0_0_0_2_1
  · exact rootCheck_2_1_1_2_0_0_0_2_2

private theorem rootCheck_2_1_1_2_0_0_0 : good 55 1 [2, 3, 38, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 2, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_2_0_0_0_2

private theorem rootCheck_2_1_1_2_0_0 : good 56 2 [3, 38, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 3, 46] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_1_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_2_0_0_2

private theorem rootCheck_2_1_1_2_0 : good 57 3 [38, 5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([2, 4, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_1_2_0_0
  · exact (hnot (by decide)).elim
  · exact (hnot (by decide)).elim

private theorem rootCheck_2_1_1_2 : good 58 38 [5, 4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_2_1_1_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_2_1_1 : good 59 5 [4, 47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([4, 6, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1_1_1
  · exact rootCheck_2_1_1_2

private theorem rootCheck_2_1 : good 60 4 [47, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5, 47] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_2_1_0
  · exact rootCheck_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_2 : good 61 47 [0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 4] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_2_1

private theorem rootCheck_3_1_0_0_0_0_0_2_2_0_0_0 : good 50 32 [33, 34, 35, 37, 1, 2, 3, 4, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([31, 33, 44] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_0_0_0_0_2_2_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_0_0_0_0_2_2_0_0_0_2

private theorem rootCheck_3_1_0_0_0_0_0_2_2_0_0 : good 51 33 [34, 35, 37, 1, 2, 3, 4, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([32, 34, 60] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_0_0_0_0_2_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_0_0_0_0_2_2_0_0_2

private theorem rootCheck_3_1_0_0_0_0_0_2_2_0 : good 52 34 [35, 37, 1, 2, 3, 4, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([33, 35, 61] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_0_0_0_0_2_2_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_0_0_0_0_2_2_0_2

private theorem rootCheck_3_1_0_0_0_0_0_2_2 : good 53 35 [37, 1, 2, 3, 4, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([34, 36, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_0_0_0_0_2_2_0
  · exact rootCheck_3_1_0_0_0_0_0_2_2_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_3_1_0_0_0_0_0_2 : good 54 37 [1, 2, 3, 4, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 18, 35] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_0_0_0_0_2_1
  · exact rootCheck_3_1_0_0_0_0_0_2_2

private theorem rootCheck_3_1_0_0_0_0_0 : good 55 1 [2, 3, 4, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 2, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_0_0_0_0_2

private theorem rootCheck_3_1_0_0_0_0 : good 56 2 [3, 4, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 3, 46] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_0_0_0_2

private theorem rootCheck_3_1_0_0_0 : good 57 3 [4, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([2, 4, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_0_0_2

private theorem rootCheck_3_1_0_0 : good 58 4 [5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5, 47] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_0_2

private theorem rootCheck_3_1_0_2_0_0_0_2_2_0_0_0 : good 50 32 [33, 34, 35, 37, 1, 2, 3, 38, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([31, 33, 44] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_2_0_0_0_2_2_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_2_0_0_0_2_2_0_0_0_2

private theorem rootCheck_3_1_0_2_0_0_0_2_2_0_0 : good 51 33 [34, 35, 37, 1, 2, 3, 38, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([32, 34, 60] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_2_0_0_0_2_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_2_0_0_0_2_2_0_0_2

private theorem rootCheck_3_1_0_2_0_0_0_2_2_0 : good 52 34 [35, 37, 1, 2, 3, 38, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([33, 35, 61] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_2_0_0_0_2_2_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_2_0_0_0_2_2_0_2

private theorem rootCheck_3_1_0_2_0_0_0_2_2 : good 53 35 [37, 1, 2, 3, 38, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([34, 36, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_2_0_0_0_2_2_0
  · exact rootCheck_3_1_0_2_0_0_0_2_2_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_3_1_0_2_0_0_0_2 : good 54 37 [1, 2, 3, 38, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 18, 35] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_2_0_0_0_2_1
  · exact rootCheck_3_1_0_2_0_0_0_2_2

private theorem rootCheck_3_1_0_2_0_0_0 : good 55 1 [2, 3, 38, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 2, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_2_0_0_0_2

private theorem rootCheck_3_1_0_2_0_0 : good 56 2 [3, 38, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 3, 46] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_2_0_0_2

private theorem rootCheck_3_1_0_2_0 : good 57 3 [38, 5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([2, 4, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_2_0_0
  · exact rootCheck_3_1_0_2_0_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_3_1_0_2 : good 58 38 [5, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_3_1_0_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_3_1_0 : good 59 5 [6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([4, 6, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_0_2

private theorem rootCheck_3_1_1_1_1 : good 57 9 [8, 7, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_1_1_1_1
  · exact rootCheck_3_1_1_1_1_2

private theorem rootCheck_3_1_1_1_2_1 : good 56 10 [39, 8, 7, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([9, 11, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_1_1_2_1_0
  · exact rootCheck_3_1_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_3_1_1_1_2 : good 57 39 [8, 7, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_1_1_2_1

private theorem rootCheck_3_1_1_1 : good 58 8 [7, 6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([7, 9, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_1_1_1
  · exact rootCheck_3_1_1_1_2

private theorem rootCheck_3_1_1 : good 59 7 [6, 48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([6, 8, 49] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1_1_1
  · exact rootCheck_3_1_1_2

private theorem rootCheck_3_1 : good 60 6 [48, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([5, 7, 48] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_3_1_0
  · exact rootCheck_3_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_3 : good 61 48 [0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 6] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_3_1

private theorem rootCheck_4_1_0_0_0_0_0_0_2 : good 53 37 [1, 2, 3, 4, 5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 18, 35] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_0_0_0_0_0_2_1
  · exact rootCheck_4_1_0_0_0_0_0_0_2_2

private theorem rootCheck_4_1_0_0_0_0_0_0 : good 54 1 [2, 3, 4, 5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 2, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_0_0_0_0_0_2

private theorem rootCheck_4_1_0_0_0_0_0 : good 55 2 [3, 4, 5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 3, 46] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_4_1_0_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_0_0_0_0_2

private theorem rootCheck_4_1_0_0_0_0 : good 56 3 [4, 5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([2, 4, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_4_1_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_0_0_0_2

private theorem rootCheck_4_1_0_0_0 : good 57 4 [5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5, 47] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_4_1_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_0_0_2

private theorem rootCheck_4_1_0_0_2_0_0_0_2 : good 53 37 [1, 2, 3, 38, 5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 18, 35] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_0_2_0_0_0_2_1
  · exact rootCheck_4_1_0_0_2_0_0_0_2_2

private theorem rootCheck_4_1_0_0_2_0_0_0 : good 54 1 [2, 3, 38, 5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 2, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_0_2_0_0_0_2

private theorem rootCheck_4_1_0_0_2_0_0 : good 55 2 [3, 38, 5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 3, 46] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_4_1_0_0_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_0_2_0_0_2

private theorem rootCheck_4_1_0_0_2_0 : good 56 3 [38, 5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([2, 4, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_4_1_0_0_2_0_0
  · exact rootCheck_4_1_0_0_2_0_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_4_1_0_0_2 : good 57 38 [5, 6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([3, 5] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_4_1_0_0_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_4_1_0_0 : good 58 5 [6, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([4, 6, 38] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_4_1_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_0_2

private theorem rootCheck_4_1_0 : good 59 6 [7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([5, 7, 48] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_4_1_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_0_2

private theorem rootCheck_4_1_1_1 : good 58 9 [8, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_1_1_1
  · exact rootCheck_4_1_1_1_2

private theorem rootCheck_4_1_1_2_1 : good 57 10 [39, 8, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([9, 11, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_4_1_1_2_1_0
  · exact rootCheck_4_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_4_1_1_2 : good 58 39 [8, 7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([8, 10] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_1_2_1

private theorem rootCheck_4_1_1 : good 59 8 [7, 49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([7, 9, 39] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1_1_1
  · exact rootCheck_4_1_1_2

private theorem rootCheck_4_1 : good 60 7 [49, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([6, 8, 49] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_4_1_0
  · exact rootCheck_4_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_4 : good 61 49 [0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 7] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_4_1

private theorem rootCheck_5_1_0_0 : good 58 18 [19, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_5_1_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_0_0_2

private theorem rootCheck_5_1_0_2_0 : good 57 17 [41, 19, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([16, 18, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_5_1_0_2_0_0
  · exact rootCheck_5_1_0_2_0_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_5_1_0_2 : good 58 41 [19, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_5_1_0_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_5_1_0 : good 59 19 [20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([18, 20, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_5_1_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_0_2

private theorem rootCheck_5_1_1_1_1_1_1_1 : good 54 26 [25, 24, 23, 22, 21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([25, 27, 43] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_1_1_1_1_1_1
  · exact rootCheck_5_1_1_1_1_1_1_1_2

private theorem rootCheck_5_1_1_1_1_1_1 : good 55 25 [24, 23, 22, 21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([24, 26, 53] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_1_1_1_1_1
  · exact rootCheck_5_1_1_1_1_1_1_2

private theorem rootCheck_5_1_1_1_1_1 : good 56 24 [23, 22, 21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([23, 25, 52] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_1_1_1_1
  · exact rootCheck_5_1_1_1_1_1_2

private theorem rootCheck_5_1_1_1_1 : good 57 23 [22, 21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([22, 24, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_1_1_1
  · exact rootCheck_5_1_1_1_1_2

private theorem rootCheck_5_1_1_1 : good 58 22 [21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([21, 23, 51] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_1_1
  · exact rootCheck_5_1_1_1_2

private theorem rootCheck_5_1_1_2_1_1_1_1 : good 54 26 [25, 24, 23, 42, 21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([25, 27, 43] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_2_1_1_1_1_1
  · exact rootCheck_5_1_1_2_1_1_1_1_2

private theorem rootCheck_5_1_1_2_1_1_1 : good 55 25 [24, 23, 42, 21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([24, 26, 53] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_2_1_1_1_1
  · exact rootCheck_5_1_1_2_1_1_1_2

private theorem rootCheck_5_1_1_2_1_1 : good 56 24 [23, 42, 21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([23, 25, 52] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_2_1_1_1
  · exact rootCheck_5_1_1_2_1_1_2

private theorem rootCheck_5_1_1_2_1 : good 57 23 [42, 21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([22, 24, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_5_1_1_2_1_0
  · exact rootCheck_5_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_5_1_1_2 : good 58 42 [21, 20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([21, 23] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_2_1

private theorem rootCheck_5_1_1 : good 59 21 [20, 50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([20, 22, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1_1_1
  · exact rootCheck_5_1_1_2

private theorem rootCheck_5_1 : good 60 20 [50, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([19, 21, 50] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_5_1_0
  · exact rootCheck_5_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_5 : good 61 50 [0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 20] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_5_1

private theorem rootCheck_6_1_0_0_0_0 : good 56 18 [19, 20, 21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_0_0_0_0_2

private theorem rootCheck_6_1_0_0_0_2_0 : good 55 17 [41, 19, 20, 21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([16, 18, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_0_0_0_2_0_0
  · exact rootCheck_6_1_0_0_0_2_0_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_6_1_0_0_0_2 : good 56 41 [19, 20, 21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_6_1_0_0_0_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_6_1_0_0_0 : good 57 19 [20, 21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([18, 20, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_0_0_0_2

private theorem rootCheck_6_1_0_0 : good 58 20 [21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([19, 21, 50] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_0_0_2

private theorem rootCheck_6_1_0_2_1_1_1_1 : good 54 26 [25, 24, 23, 42, 21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([25, 27, 43] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_0_2_1_1_1_1_1
  · exact rootCheck_6_1_0_2_1_1_1_1_2

private theorem rootCheck_6_1_0_2_1_1_1 : good 55 25 [24, 23, 42, 21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([24, 26, 53] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_0_2_1_1_1_1
  · exact rootCheck_6_1_0_2_1_1_1_2

private theorem rootCheck_6_1_0_2_1_1 : good 56 24 [23, 42, 21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([23, 25, 52] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_0_2_1_1_1
  · exact rootCheck_6_1_0_2_1_1_2

private theorem rootCheck_6_1_0_2_1 : good 57 23 [42, 21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([22, 24, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_0_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_6_1_0_2 : good 58 42 [21, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([21, 23] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_0_2_1

private theorem rootCheck_6_1_0 : good 59 21 [22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([20, 22, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_0_2

private theorem rootCheck_6_1_1_1_1_1_1 : good 55 27 [26, 25, 24, 23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([26, 28, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_1_1_1_1_1_1
  · exact rootCheck_6_1_1_1_1_1_1_2

private theorem rootCheck_6_1_1_1_1_1 : good 56 26 [25, 24, 23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([25, 27, 43] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_1_1_1_1_1
  · exact rootCheck_6_1_1_1_1_1_2

private theorem rootCheck_6_1_1_1_1 : good 57 25 [24, 23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([24, 26, 53] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_1_1_1_1
  · exact rootCheck_6_1_1_1_1_2

private theorem rootCheck_6_1_1_1 : good 58 24 [23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([23, 25, 52] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_1_1_1
  · exact rootCheck_6_1_1_1_2

private theorem rootCheck_6_1_1_2_0_0_0_0 : good 54 18 [19, 20, 21, 42, 23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_1_2_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_1_2_0_0_0_0_2

private theorem rootCheck_6_1_1_2_0_0_0_2_0 : good 53 17 [41, 19, 20, 21, 42, 23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([16, 18, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_1_2_0_0_0_2_0_0
  · exact rootCheck_6_1_1_2_0_0_0_2_0_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_6_1_1_2_0_0_0_2 : good 54 41 [19, 20, 21, 42, 23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_6_1_1_2_0_0_0_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_6_1_1_2_0_0_0 : good 55 19 [20, 21, 42, 23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([18, 20, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_1_2_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_1_2_0_0_0_2

private theorem rootCheck_6_1_1_2_0_0 : good 56 20 [21, 42, 23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([19, 21, 50] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_1_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_1_2_0_0_2

private theorem rootCheck_6_1_1_2_0 : good 57 21 [42, 23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([20, 22, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_1_2_0_0
  · exact (hnot (by decide)).elim
  · exact (hnot (by decide)).elim

private theorem rootCheck_6_1_1_2 : good 58 42 [23, 22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([21, 23] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_6_1_1_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_6_1_1 : good 59 23 [22, 51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([22, 24, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1_1_1
  · exact rootCheck_6_1_1_2

private theorem rootCheck_6_1 : good 60 22 [51, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([21, 23, 51] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_6_1_0
  · exact rootCheck_6_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_6 : good 61 51 [0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 22] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_6_1

private theorem rootCheck_7_1_0_0_0_0_0_0 : good 54 18 [19, 20, 21, 22, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_0_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_0_0_0_0_0_0_2

private theorem rootCheck_7_1_0_0_0_0_0_2_0 : good 53 17 [41, 19, 20, 21, 22, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([16, 18, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_0_0_0_0_2_0_0
  · exact rootCheck_7_1_0_0_0_0_0_2_0_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_7_1_0_0_0_0_0_2 : good 54 41 [19, 20, 21, 22, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_7_1_0_0_0_0_0_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_7_1_0_0_0_0_0 : good 55 19 [20, 21, 22, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([18, 20, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_0_0_0_0_0_2

private theorem rootCheck_7_1_0_0_0_0 : good 56 20 [21, 22, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([19, 21, 50] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_0_0_0_0_2

private theorem rootCheck_7_1_0_0_0 : good 57 21 [22, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([20, 22, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_0_0_0_2

private theorem rootCheck_7_1_0_0 : good 58 22 [23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([21, 23, 51] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_0_0_2

private theorem rootCheck_7_1_0_2_0_0_0_0 : good 54 18 [19, 20, 21, 42, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_2_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_0_2_0_0_0_0_2

private theorem rootCheck_7_1_0_2_0_0_0_2_0 : good 53 17 [41, 19, 20, 21, 42, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([16, 18, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_2_0_0_0_2_0_0
  · exact rootCheck_7_1_0_2_0_0_0_2_0_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_7_1_0_2_0_0_0_2 : good 54 41 [19, 20, 21, 42, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_7_1_0_2_0_0_0_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_7_1_0_2_0_0_0 : good 55 19 [20, 21, 42, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([18, 20, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_2_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_0_2_0_0_0_2

private theorem rootCheck_7_1_0_2_0_0 : good 56 20 [21, 42, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([19, 21, 50] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_0_2_0_0_2

private theorem rootCheck_7_1_0_2_0 : good 57 21 [42, 23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([20, 22, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_2_0_0
  · exact rootCheck_7_1_0_2_0_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_7_1_0_2 : good 58 42 [23, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([21, 23] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_7_1_0_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_7_1_0 : good 59 23 [24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([22, 24, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_0_2

private theorem rootCheck_7_1_1_1_1 : good 57 27 [26, 25, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([26, 28, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_1_1_1_1
  · exact rootCheck_7_1_1_1_1_2

private theorem rootCheck_7_1_1_1_2_1 : good 56 28 [43, 26, 25, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([27, 29, 43] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_1_1_2_1_0
  · exact rootCheck_7_1_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_7_1_1_1_2 : good 57 43 [26, 25, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([26, 28] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_1_1_2_1

private theorem rootCheck_7_1_1_1 : good 58 26 [25, 24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([25, 27, 43] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_1_1_1
  · exact rootCheck_7_1_1_1_2

private theorem rootCheck_7_1_1 : good 59 25 [24, 52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([24, 26, 53] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1_1_1
  · exact rootCheck_7_1_1_2

private theorem rootCheck_7_1 : good 60 24 [52, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([23, 25, 52] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_7_1_0
  · exact rootCheck_7_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_7 : good 61 52 [0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 24] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_7_1

private theorem rootCheck_8_1_0_0_0_0_0_0_0 : good 53 18 [19, 20, 21, 22, 23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_0_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_0_0_0_0_0_0_2

private theorem rootCheck_8_1_0_0_0_0_0_0 : good 54 19 [20, 21, 22, 23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([18, 20, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_0_0_0_0_0_2

private theorem rootCheck_8_1_0_0_0_0_0 : good 55 20 [21, 22, 23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([19, 21, 50] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_0_0_0_0_2

private theorem rootCheck_8_1_0_0_0_0 : good 56 21 [22, 23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([20, 22, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_0_0_0_2

private theorem rootCheck_8_1_0_0_0 : good 57 22 [23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([21, 23, 51] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_0_0_2

private theorem rootCheck_8_1_0_0_2_0_0_0_0 : good 53 18 [19, 20, 21, 42, 23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([17, 19, 37] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_2_0_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_0_2_0_0_0_0_2

private theorem rootCheck_8_1_0_0_2_0_0_0 : good 54 19 [20, 21, 42, 23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([18, 20, 41] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_2_0_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_0_2_0_0_0_2

private theorem rootCheck_8_1_0_0_2_0_0 : good 55 20 [21, 42, 23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([19, 21, 50] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_2_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_0_2_0_0_2

private theorem rootCheck_8_1_0_0_2_0 : good 56 21 [42, 23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([20, 22, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_2_0_0
  · exact rootCheck_8_1_0_0_2_0_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_8_1_0_0_2 : good 57 42 [23, 24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([21, 23] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact rootCheck_8_1_0_0_2_0
  · exact (hnot (by decide)).elim

private theorem rootCheck_8_1_0_0 : good 58 23 [24, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([22, 24, 42] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_0_2

private theorem rootCheck_8_1_0 : good 59 24 [25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([23, 25, 52] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0_0
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_0_2

private theorem rootCheck_8_1_1_1 : good 58 27 [26, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([26, 28, 45] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_1_1_1
  · exact rootCheck_8_1_1_1_2

private theorem rootCheck_8_1_1_2_1 : good 57 28 [43, 26, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([27, 29, 43] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_1_2_1_0
  · exact rootCheck_8_1_1_2_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_8_1_1_2 : good 58 43 [26, 25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([26, 28] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_1_2_1

private theorem rootCheck_8_1_1 : good 59 26 [25, 53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([25, 27, 43] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1_1_1
  · exact rootCheck_8_1_1_2

private theorem rootCheck_8_1 : good 60 25 [53, 0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([24, 26, 53] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact rootCheck_8_1_0
  · exact rootCheck_8_1_1
  · exact (hnot (by decide)).elim

private theorem rootCheck_8 : good 61 53 [0] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([0, 25] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact (hnot (by decide)).elim
  · exact rootCheck_8_1

private theorem rootCheck : good 62 0 [] = true := by
  apply good_cons (by decide)
  intro w hw hnot
  change w ∈ ([1, 46, 47, 48, 49, 50, 51, 52, 53] : List (Fin 62)) at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rootCheck_0
  · exact rootCheck_1
  · exact rootCheck_2
  · exact rootCheck_3
  · exact rootCheck_4
  · exact rootCheck_5
  · exact rootCheck_6
  · exact rootCheck_7
  · exact rootCheck_8

theorem checked : good 62 0 [] = true := rootCheck

end Zhan62
