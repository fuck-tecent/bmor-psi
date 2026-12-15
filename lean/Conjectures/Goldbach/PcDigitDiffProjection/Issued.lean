import Conjectures.Goldbach.PcDigitDiffProjection.Test0L82

namespace DigitCover.Rim.Guide
open Finset

theorem pair141d1 (r : ℕ) (hr : r ∈ range 2) : Success 141 139 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L70,rfl,rfl,w1L70_pass,w1L70_w0⟩
  · exact ⟨w1L69,rfl,rfl,w1L69_pass,w1L69_w1⟩

theorem pair143d1 (r : ℕ) (hr : r ∈ range 2) : Success 143 141 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L71,rfl,rfl,w1L71_pass,w1L71_w0⟩
  · exact ⟨w1L70,rfl,rfl,w1L70_pass,w1L70_w1⟩

theorem pair145d1 (r : ℕ) (hr : r ∈ range 2) : Success 145 143 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L72,rfl,rfl,w1L72_pass,w1L72_w0⟩
  · exact ⟨w1L71,rfl,rfl,w1L71_pass,w1L71_w1⟩

theorem pair147d1 (r : ℕ) (hr : r ∈ range 2) : Success 147 145 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L73,rfl,rfl,w1L73_pass,w1L73_w0⟩
  · exact ⟨w1L72,rfl,rfl,w1L72_pass,w1L72_w1⟩

theorem pair149d1 (r : ℕ) (hr : r ∈ range 2) : Success 149 147 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L74,rfl,rfl,w1L74_pass,w1L74_w0⟩
  · exact ⟨w1L73,rfl,rfl,w1L73_pass,w1L73_w1⟩

theorem pair151d1 (r : ℕ) (hr : r ∈ range 2) : Success 151 149 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L75,rfl,rfl,w1L75_pass,w1L75_w0⟩
  · exact ⟨w1L74,rfl,rfl,w1L74_pass,w1L74_w1⟩

theorem pair153d1 (r : ℕ) (hr : r ∈ range 2) : Success 153 151 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L76,rfl,rfl,w1L76_pass,w1L76_w0⟩
  · exact ⟨w1L75,rfl,rfl,w1L75_pass,w1L75_w1⟩

theorem pair155d1 (r : ℕ) (hr : r ∈ range 2) : Success 155 153 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L77,rfl,rfl,w1L77_pass,w1L77_w0⟩
  · exact ⟨w1L76,rfl,rfl,w1L76_pass,w1L76_w1⟩

theorem pair157d1 (r : ℕ) (hr : r ∈ range 2) : Success 157 155 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L78,rfl,rfl,w1L78_pass,w1L78_w0⟩
  · exact ⟨w1L77,rfl,rfl,w1L77_pass,w1L77_w1⟩

theorem pair159d1 (r : ℕ) (hr : r ∈ range 2) : Success 159 157 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L79,rfl,rfl,w1L79_pass,w1L79_w0⟩
  · exact ⟨w1L78,rfl,rfl,w1L78_pass,w1L78_w1⟩

theorem pair161d1 (r : ℕ) (hr : r ∈ range 2) : Success 161 159 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L80,rfl,rfl,w1L80_pass,w1L80_w0⟩
  · exact ⟨w1L79,rfl,rfl,w1L79_pass,w1L79_w1⟩

theorem pair163d1 (r : ℕ) (hr : r ∈ range 2) : Success 163 161 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w1L81,rfl,rfl,w1L81_pass,w1L81_w0⟩
  · exact ⟨w1L80,rfl,rfl,w1L80_pass,w1L80_w1⟩

theorem family1 (k : ℕ) (hk : 70 ≤ k) (hu : k < 82) (r : ℕ) (hr : r ∈ range 2) :
    Success (2*k+1) (2*k+1-2) r := by
  interval_cases k
  · exact pair141d1 r hr
  · exact pair143d1 r hr
  · exact pair145d1 r hr
  · exact pair147d1 r hr
  · exact pair149d1 r hr
  · exact pair151d1 r hr
  · exact pair153d1 r hr
  · exact pair155d1 r hr
  · exact pair157d1 r hr
  · exact pair159d1 r hr
  · exact pair161d1 r hr
  · exact pair163d1 r hr

theorem pair141d0 (r : ℕ) (hr : r ∈ range 2) : Success 141 141 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L71,rfl,rfl,w0L71_pass,w0L71_w0⟩
  · exact ⟨w0L70,rfl,rfl,w0L70_pass,w0L70_w1⟩

theorem pair143d0 (r : ℕ) (hr : r ∈ range 2) : Success 143 143 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L72,rfl,rfl,w0L72_pass,w0L72_w0⟩
  · exact ⟨w0L71,rfl,rfl,w0L71_pass,w0L71_w1⟩

theorem pair145d0 (r : ℕ) (hr : r ∈ range 2) : Success 145 145 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L73,rfl,rfl,w0L73_pass,w0L73_w0⟩
  · exact ⟨w0L72,rfl,rfl,w0L72_pass,w0L72_w1⟩

theorem pair147d0 (r : ℕ) (hr : r ∈ range 2) : Success 147 147 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L74,rfl,rfl,w0L74_pass,w0L74_w0⟩
  · exact ⟨w0L73,rfl,rfl,w0L73_pass,w0L73_w1⟩

theorem pair149d0 (r : ℕ) (hr : r ∈ range 2) : Success 149 149 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L75,rfl,rfl,w0L75_pass,w0L75_w0⟩
  · exact ⟨w0L74,rfl,rfl,w0L74_pass,w0L74_w1⟩

theorem pair151d0 (r : ℕ) (hr : r ∈ range 2) : Success 151 151 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L76,rfl,rfl,w0L76_pass,w0L76_w0⟩
  · exact ⟨w0L75,rfl,rfl,w0L75_pass,w0L75_w1⟩

theorem pair153d0 (r : ℕ) (hr : r ∈ range 2) : Success 153 153 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L77,rfl,rfl,w0L77_pass,w0L77_w0⟩
  · exact ⟨w0L76,rfl,rfl,w0L76_pass,w0L76_w1⟩

theorem pair155d0 (r : ℕ) (hr : r ∈ range 2) : Success 155 155 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L78,rfl,rfl,w0L78_pass,w0L78_w0⟩
  · exact ⟨w0L77,rfl,rfl,w0L77_pass,w0L77_w1⟩

theorem pair157d0 (r : ℕ) (hr : r ∈ range 2) : Success 157 157 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L79,rfl,rfl,w0L79_pass,w0L79_w0⟩
  · exact ⟨w0L78,rfl,rfl,w0L78_pass,w0L78_w1⟩

theorem pair159d0 (r : ℕ) (hr : r ∈ range 2) : Success 159 159 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L80,rfl,rfl,w0L80_pass,w0L80_w0⟩
  · exact ⟨w0L79,rfl,rfl,w0L79_pass,w0L79_w1⟩

theorem pair161d0 (r : ℕ) (hr : r ∈ range 2) : Success 161 161 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L81,rfl,rfl,w0L81_pass,w0L81_w0⟩
  · exact ⟨w0L80,rfl,rfl,w0L80_pass,w0L80_w1⟩

theorem pair163d0 (r : ℕ) (hr : r ∈ range 2) : Success 163 163 r := by
  rw [mem_range] at hr
  interval_cases r
  · exact ⟨w0L82,rfl,rfl,w0L82_pass,w0L82_w0⟩
  · exact ⟨w0L81,rfl,rfl,w0L81_pass,w0L81_w1⟩

theorem family0 (k : ℕ) (hk : 70 ≤ k) (hu : k < 82) (r : ℕ) (hr : r ∈ range 2) :
    Success (2*k+1) (2*k+1-0) r := by
  interval_cases k
  · exact pair141d0 r hr
  · exact pair143d0 r hr
  · exact pair145d0 r hr
  · exact pair147d0 r hr
  · exact pair149d0 r hr
  · exact pair151d0 r hr
  · exact pair153d0 r hr
  · exact pair155d0 r hr
  · exact pair157d0 r hr
  · exact pair159d0 r hr
  · exact pair161d0 r hr
  · exact pair163d0 r hr

theorem all_issued : issued := by
  intro b hb ht ho m hm r hr
  obtain ⟨k,rfl⟩ := ho
  rcases hm with rfl|rfl
  · exact family1 k (by omega) (by omega) r hr
  exact family0 k (by omega) (by omega) r hr

end DigitCover.Rim.Guide
