import AltizioUpper

open Complex Filter Finset Topology

namespace AltizioLimit

private def disk : Set ℂ := Metric.closedBall 2 1

theorem exists_minimizer (n : ℕ) : ∃ z : ℂ, ‖z - 2‖ ≤ 1 ∧
    ∀ w : ℂ, ‖w - 2‖ ≤ 1 → score n z ≤ score n w := by
  have compact : IsCompact disk := isCompact_closedBall _ _
  have nonempty : disk.Nonempty := ⟨2, by simp [disk]⟩
  have c : ContinuousOn (score n) disk := by
    unfold score
    apply ContinuousOn.norm
    refine ContinuousOn.div (by fun_prop) continuousOn_id ?_
    intro z hz hz0
    have hz1 : ‖z - 2‖ ≤ 1 := by simpa [disk, dist_eq_norm] using hz
    have h := (norm_bounds hz1).1
    norm_num [hz0] at h
  obtain ⟨z, hz, mono⟩ := compact.exists_isMinOn nonempty c
  refine ⟨z, by simpa [disk, dist_eq_norm] using hz, fun w hw => ?_⟩
  exact mono (by simpa [disk, dist_eq_norm] using hw : w ∈ disk)

theorem seq_of_minimizers {points : ℕ → ℂ}
    (inside : ∀ n, ‖points n - 2‖ ≤ 1)
    (least : ∀ n w, ‖w - 2‖ ≤ 1 → score n (points n) ≤ score n w) :
    Tendsto points atTop (𝓝 1) := by
  have upper : ∀ᶠ n in atTop, score n (points n) ≤ turn + 1 := by
    have wUpper := (tendsto_order.mp witness_score_limit).2 (turn+1) (by linarith)
    filter_upwards [eventually_disk, wUpper] with n hn hu
    exact (least n (witness n) hn).trans hu.le
  have right : Tendsto (fun n : ℕ => (6*(turn+1)) * (n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using inv_nat_limit.const_mul (6*(turn+1))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds right
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [upper, eventually_gt_atTop (0 : ℕ)] with n hn hnPos
  have pn : 0 < (n : ℝ) := by exact_mod_cast hnPos
  rw [dist_eq_norm, ← div_eq_mul_inv]
  apply (le_div_iff₀ pn).mpr
  rw [mul_comm]
  exact (concentrate (inside n) n).trans (mul_le_mul_of_nonneg_left hn (by norm_num))

theorem exact_of_uniform_bound
    (bound : ∀ (n : ℕ), 0 < n → ∀ z : ℂ, ‖z - 2‖ ≤ 1 →
      min (n : ℝ) (2 * Real.pi) ≤ ‖∑ k ∈ range n, z ^ k‖) :
    Tendsto
      (fun n : ℕ =>
        sInf {x : ℝ | ∃ z : ℂ,
          ‖z - 2‖ ≤ 1 ∧ x = score n z})
      atTop (𝓝 turn) := by
  classical
  choose points inside least using exists_minimizer
  have zLimit := seq_of_minimizers inside least
  have left : Tendsto (fun n : ℕ => turn / ‖points n‖) atTop (𝓝 turn) := by
    have denom : Tendsto (fun n => ‖points n‖) atTop (𝓝 (1:ℝ)) := by simpa using zLimit.norm
    have constantLimit : Tendsto (fun _ : ℕ => turn) atTop (𝓝 turn) := tendsto_const_nhds
    have h := constantLimit.div denom one_ne_zero
    change Tendsto (fun n : ℕ => turn / ‖points n‖) atTop (𝓝 (turn / 1)) at h
    simpa only [div_one] using h
  have low : ∀ᶠ n in atTop, turn / ‖points n‖ ≤ score n (points n) := by
    have big := (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) turn
    filter_upwards [eventually_gt_atTop (0 : ℕ), big] with n hn hbig
    have h := bound n hn (points n) (inside n)
    change min (n : ℝ) turn ≤ _ at h
    rw [min_eq_right hbig] at h
    unfold score
    rw [norm_div]
    exact div_le_div_of_nonneg_right h (norm_nonneg _)
  have up : ∀ᶠ n in atTop, score n (points n) ≤ score n (witness n) :=
    eventually_disk.mono (fun n hn => least n (witness n) hn)
  have squeeze := tendsto_of_tendsto_of_tendsto_of_le_of_le' left witness_score_limit low up
  apply squeeze.congr
  intro n
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨points n, inside n, rfl⟩, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  exact least n z hz

end AltizioLimit
