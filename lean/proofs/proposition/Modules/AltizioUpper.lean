import AltizioGeometry

open Complex Filter Finset Topology

namespace AltizioLimit

noncomputable def turn : ℝ := 2 * Real.pi
noncomputable def angle (n : ℕ) : ℝ := turn * (n : ℝ)⁻¹
noncomputable def witness (n : ℕ) : ℂ := onRay (angle n)

theorem turn_pos : 0 < turn := by unfold turn; positivity

theorem inv_nat_limit : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem angle_limit : Tendsto angle atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => turn * (n : ℝ)⁻¹) atTop (𝓝 0)
  simpa only [mul_zero] using inv_nat_limit.const_mul turn

theorem radius_limit : Tendsto (fun n => radius (angle n)) atTop (𝓝 1) := by
  unfold radius
  simpa using ((angle_limit.pow 2).const_add 1).add ((angle_limit.pow 4).const_mul (2:ℝ))

theorem eventually_disk : ∀ᶠ n in atTop, ‖witness n - 2‖ ≤ 1 := by
  have bound := (tendsto_order.mp (angle_limit.pow 2)).2 (1/16 : ℝ) (by norm_num)
  exact bound.mono fun n hn => ray_in_disk hn.le

theorem n_radius_gap : Tendsto (fun n : ℕ => (n : ℝ) * (radius (angle n) - 1)) atTop (𝓝 0) := by
  have expr : Tendsto
      (fun n : ℕ => turn^2 * (n:ℝ)⁻¹ + (2*turn^4) * ((n:ℝ)⁻¹)^3) atTop (𝓝 0) := by
    simpa using (inv_nat_limit.const_mul (turn^2)).add ((inv_nat_limit.pow 3).const_mul (2*turn^4))
  apply expr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [angle, radius]
  field_simp
  ring

theorem n_squared_radius_gap :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * (radius (angle n) - 1)) atTop (𝓝 (turn^2)) := by
  have expr : Tendsto (fun n : ℕ => turn^2 + (2*turn^4)*((n : ℝ)⁻¹)^2) atTop (𝓝 (turn^2)) := by
    simpa using ((inv_nat_limit.pow 2).const_mul (2*turn^4)).const_add (turn^2)
  apply expr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [angle, radius]
  field_simp
  ring

theorem n_angle_square : Tendsto (fun n : ℕ => (n : ℝ) * (angle n)^2) atTop (𝓝 0) := by
  have expr : Tendsto (fun n : ℕ => turn^2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using inv_nat_limit.const_mul (turn^2)
  apply expr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [angle]
  field_simp

theorem radius_power_limit : Tendsto (fun n : ℕ => radius (angle n)^n) atTop (𝓝 1) := by
  have right : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (radius (angle n) - 1))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp n_radius_gap
    change Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (radius (angle n) - 1))) atTop (𝓝 (Real.exp 0)) at h
    simpa only [Real.exp_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds right
    (Eventually.of_forall fun n => one_le_pow₀ (radius_ge (angle n))) ?_
  exact Eventually.of_forall fun n => by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by have := radius_ge (angle n); linarith)
    simpa using Real.add_one_le_exp (radius (angle n) - 1)

noncomputable def meanGeometric (n : ℕ) : ℝ :=
  (∑ k ∈ range n, radius (angle n) ^ k) / (n : ℝ)

theorem mean_limit : Tendsto meanGeometric atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds radius_power_limit ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have pn : 0 < (n : ℝ) := by exact_mod_cast hn
    have hsum := sum_le_sum (s := range n) (fun k _ => one_le_pow₀ (radius_ge (angle n)) (n := k))
    apply (le_div_iff₀ pn).mpr
    simpa [meanGeometric] using hsum
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have pn : 0 < (n : ℝ) := by exact_mod_cast hn
    have hsum := sum_le_sum (s := range n)
      (fun k hk => pow_le_pow_right₀ (radius_ge (angle n)) (Nat.le_of_lt (mem_range.mp hk)))
    apply (div_le_iff₀ pn).mpr
    simpa [meanGeometric, mul_comm] using hsum

theorem scaled_distance_complex :
    Tendsto (fun n : ℕ => (n:ℂ) * (witness n - 1)) atTop (𝓝 ((turn:ℂ)*I)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have major := n_radius_gap.add n_angle_square
  simp only [add_zero] at major
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major
    (Eventually.of_forall fun n => dist_nonneg) ?_
  have smallt := (tendsto_order.mp angle_limit).2 1 (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℕ), smallt] with n hn hsmall
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have tNonneg : 0 ≤ angle n := mul_nonneg turn_pos.le (by positivity)
  have tNorm : ‖(angle n : ℂ) * I‖ = angle n := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg tNonneg]
  have expBound := Complex.norm_exp_sub_one_sub_id_le (x := (angle n : ℂ)*I)
    (by rw [tNorm]; exact hsmall.le)
  rw [tNorm] at expBound
  have nAngle : (n : ℂ) * (angle n : ℂ) = (turn : ℂ) := by
    have real : (n : ℝ) * angle n = turn := by unfold angle; field_simp
    exact_mod_cast real
  have rearrange : (n:ℂ) * (witness n - 1) - (turn:ℂ)*I =
      (n:ℂ) * (((radius (angle n):ℂ) - 1) * Complex.exp ((angle n:ℂ)*I) +
        (Complex.exp ((angle n:ℂ)*I) - 1 - (angle n:ℂ)*I)) := by
    rw [← nAngle]
    simp only [witness, onRay]
    ring
  rw [dist_eq_norm, rearrange, norm_mul, Complex.norm_natCast, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖((radius (angle n):ℂ) - 1) * Complex.exp ((angle n:ℂ)*I)‖ +
        ‖Complex.exp ((angle n:ℂ)*I) - 1 - (angle n:ℂ)*I‖ := norm_add_le _ _
    _ ≤ (radius (angle n) - 1) + (angle n)^2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (radius_ge (angle n)))]
      gcongr
      simpa only [Complex.ofReal_one] using expBound

theorem denominator_limit : Tendsto (fun n : ℕ => ‖witness n‖ * ‖(n:ℂ)*(witness n - 1)‖)
    atTop (𝓝 turn) := by
  have witnessNorm : Tendsto (fun n : ℕ => ‖witness n‖) atTop (𝓝 1) :=
    radius_limit.congr fun n => (onRay_norm (angle n)).symm
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg turn_pos.le]
    using witnessNorm.mul scaled_distance_complex.norm

theorem witness_score_limit : Tendsto (fun n : ℕ => score n (witness n)) atTop (𝓝 turn) := by
  have hLim := (mean_limit.mul n_squared_radius_gap).div denominator_limit turn_pos.ne'
  have val : 1 * turn ^ 2 / turn = turn := by field_simp
  rw [val] at hLim
  apply hLim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have anglePos : 0 < angle n := mul_pos turn_pos (inv_pos.mpr pn)
  have rgt : 1 < radius (angle n) := by
    unfold radius
    nlinarith [sq_pos_of_pos anglePos, sq_nonneg ((angle n)^2)]
  have normw : ‖witness n‖ = radius (angle n) := onRay_norm _
  have wne : witness n ≠ 1 := by
    intro h
    rw [h, norm_one] at normw
    exact rgt.ne' normw.symm
  have hdist : ‖witness n - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr wne)
  have rne : radius (angle n) ≠ 0 := by positivity
  have nAngle : (n : ℂ) * (angle n : ℂ) = (turn : ℂ) := by
    have real : (n : ℝ) * angle n = turn := by unfold angle; field_simp
    exact_mod_cast real
  have phase : Complex.exp ((angle n : ℂ)*I)^n = 1 := by
    rw [← Complex.exp_nat_mul, ← mul_assoc, nAngle]
    simpa [turn, Complex.ofReal_mul] using Complex.exp_two_pi_mul_I
  have power : (witness n)^n = (radius (angle n):ℂ)^n := by
    simp [witness, onRay, mul_pow, phase]
  have numerator : ‖witness n ^ n - 1‖ = radius (angle n)^n - 1 := by
    rw [power, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (radius_ge _)))]
  have proper : ‖(∑ k ∈ range n, witness n ^ k)‖ =
      (radius (angle n)^n - 1) / ‖witness n - 1‖ := by
    apply (eq_div_iff (by exact hdist)).mpr
    rw [← norm_mul, geom_sum_mul, numerator]
  change meanGeometric n * ((n:ℝ)^2 * (radius (angle n)-1)) /
      (‖witness n‖ * ‖(n:ℂ)*(witness n-1)‖) = score n (witness n)
  rw [score, norm_div, proper, norm_mul, Complex.norm_natCast, normw,
    ← geom_sum_mul (radius (angle n)) n]
  unfold meanGeometric
  field_simp

end AltizioLimit
