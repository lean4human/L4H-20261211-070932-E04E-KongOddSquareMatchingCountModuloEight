import Target
import OddGridCenterMatrix

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  obtain ⟨c, hc, hK⟩ := OddGrid.center_count_odd_square k
  obtain ⟨m, hm, hmod⟩ := OddGrid.total_count_given_center k c hc hK
  exact ⟨m, (OddGrid.grid_count_eq_frozen k).trans hm, hmod⟩
