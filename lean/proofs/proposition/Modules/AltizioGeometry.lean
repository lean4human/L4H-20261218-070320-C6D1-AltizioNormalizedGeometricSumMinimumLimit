import Mathlib

open Complex Filter Finset Topology

namespace AltizioLimit

noncomputable def score (n : ℕ) (z : ℂ) : ℝ :=
  ‖(∑ k ∈ range n, z ^ k) / z‖

theorem radial {z : ℂ} (hz : ‖z - 2‖ ≤ 1) :
    1 + 2 * ‖z - 1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have disk : ‖z - 2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - 2)]
  rw [Complex.sq_norm, Complex.normSq_apply] at disk
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  norm_num [Complex.sub_re, Complex.sub_im] at *
  nlinarith

theorem norm_bounds {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 := by
  have law := radial hz
  refine ⟨?_, ?_⟩
  · nlinarith [norm_nonneg z, sq_nonneg ‖z - 1‖]
  · calc
      ‖z‖ = ‖z - 2 + 2‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 := by norm_num; linarith

theorem geom_norm_bound {z : ℂ} (hz : 1 ≤ ‖z‖) (n : ℕ) :
    (n : ℝ) * (‖z‖ - 1) ≤ ‖z ^ n - 1‖ := by
  have hsum : (n : ℝ) ≤ ∑ k ∈ range n, ‖z‖ ^ k := by
    calc
      (n : ℝ) = ∑ _ ∈ range n, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun _ _ => one_le_pow₀ hz)
  calc
    _ ≤ (∑ k ∈ range n, ‖z‖ ^ k) * (‖z‖ - 1) :=
      mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hz)
    _ = ‖z‖ ^ n - 1 := geom_sum_mul _ _
    _ ≤ ‖z ^ n - 1‖ := by simpa using norm_sub_norm_le (z^n) (1:ℂ)

theorem concentrate {z : ℂ} (hz : ‖z - 2‖ ≤ 1) (n : ℕ) :
    (n : ℝ) * ‖z - 1‖ ≤ 6 * score n z := by
  by_cases atOne : z = 1
  · subst z
    simp [score]
  obtain ⟨rlo,rhi⟩ := norm_bounds hz
  have zagain : z ≠ 0 := by
    intro h
    norm_num [h] at rlo
  have distance : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr atOne)
  have identity : ‖z ^ n - 1‖ = score n z * (‖z‖ * ‖z - 1‖) := by
    rw [← geom_sum_mul z n, norm_mul, score, norm_div]
    field_simp
  have rdiff : 2 * ‖z-1‖^2 ≤ (‖z‖ - 1) * (‖z‖ + 1) := by
    nlinarith [radial hz]
  have key : (n : ℝ) * (2 * ‖z - 1‖^2) ≤
      (score n z * (‖z‖ * ‖z - 1‖)) * (‖z‖ + 1) := calc
    _ ≤ (n : ℝ) * ((‖z‖ - 1) * (‖z‖ + 1)) := by gcongr
    _ = ((n : ℝ) * (‖z‖ - 1)) * (‖z‖ + 1) := by ring
    _ ≤ _ := by rw [← identity]; gcongr; exact geom_norm_bound rlo n
  have scaled : (n : ℝ) * (2 * ‖z - 1‖) ≤ score n z * (‖z‖ * (‖z‖ + 1)) := by
    apply (mul_le_mul_iff_left₀ distance).mp
    convert key using 1 <;> ring
  have scorepos : 0 ≤ score n z := norm_nonneg _
  have factor : ‖z‖ * (‖z‖ + 1) ≤ 12 := by
    calc
      _ ≤ (3 : ℝ) * (3+1) := by
        exact mul_le_mul rhi (by linarith) (by positivity) (by norm_num)
      _ = 12 := by norm_num
  nlinarith [scaled.trans (mul_le_mul_of_nonneg_left factor scorepos)]

noncomputable def radius (t : ℝ) : ℝ := 1 + t^2 + 2*t^4
noncomputable def onRay (t : ℝ) : ℂ := (radius t : ℂ) * Complex.exp ((t:ℂ) * I)

theorem radius_ge (t : ℝ) : 1 ≤ radius t := by
  unfold radius
  nlinarith [sq_nonneg t, sq_nonneg (t^2)]

theorem onRay_norm (t : ℝ) : ‖onRay t‖ = radius t := by
  rw [onRay, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (radius_ge t))]

theorem ray_in_disk {t : ℝ} (small : t ^ 2 ≤ 1/16) : ‖onRay t - 2‖ ≤ 1 := by
  have reZ : (onRay t).re = radius t * Real.cos t := by
    rw [onRay, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have normZ := onRay_norm t
  have diskSq : ‖onRay t - 2‖ ^ 2 ≤ 1 := by
    have eq : ‖onRay t - 2‖ ^ 2 = (radius t)^2 - 4*(radius t * Real.cos t) + 4 := by
      have zSq := Complex.sq_norm (onRay t)
      rw [normZ, Complex.normSq_apply] at zSq
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num [Complex.sub_re, Complex.sub_im]
      nlinarith
    rw [eq]
    have rnonneg : 0 ≤ 4 * radius t := by have := radius_ge t; linarith
    have cos_est := mul_le_mul_of_nonneg_left
      (Real.one_sub_sq_div_two_le_cos (x := t)) rnonneg
    have sixth : t^6 ≤ t^4 * (1/16) := by
      calc
        t^6 = t^4 * t^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left small (by positivity)
    have eighth : t^8 ≤ t^4 * (1/256) := by
      have fourth : t^4 ≤ 1 / 256 := by
        convert mul_le_mul small small (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 1/16) using 1 <;> ring
      calc
        t^8 = t^4 * t^4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left fourth (by positivity)
    have poly : (radius t)^2 - (4 * radius t) * (1 - t^2 / 2) + 4 =
        1 - t^4 + 8*t^6 + 4*t^8 := by unfold radius; ring
    linarith [sq_nonneg (t^2)]
  nlinarith [norm_nonneg (onRay t - 2)]

end AltizioLimit
