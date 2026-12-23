import Target
import InversionBounds

open Franklin1324321

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨1/512,2,8,by norm_num,by norm_num,by decide,?_⟩
  intro n hn
  have hn' : n ≤ 8 * (n/4) := by omega
  have hh : (n : ℝ) ≤ 8 * (↑(n/4 : ℕ) : ℝ) := by exact_mod_cast hn'
  have hl : (↑(n/4 : ℕ) : ℝ)^3 ≤ count n := by exact_mod_cast lower n
  have hu : (count n : ℝ) ≤ (n : ℝ) * (2 * (n * (n : ℝ))) := by
    exact_mod_cast upper (n := n) (by omega)
  constructor
  · have hp := pow_le_pow_left₀ (by positivity) hh 3
    linarith
  · linarith
