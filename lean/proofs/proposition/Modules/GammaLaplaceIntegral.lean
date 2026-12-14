import GammaLaplaceDensity
import GammaLogSecond

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

private theorem exp_weighted_integral {r : ℝ} (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, s * Real.exp (-(r * s))) = (r ^ 2)⁻¹ := by
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hr
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hi
  simpa [Real.rpow_natCast, ← inv_pow, one_div] using hi

private theorem exp_weighted_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-(r * s))) (Ioi 0) := by
  simpa [Real.rpow_one, mul_comm] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) (by norm_num) hr)

/-- The Laplace transform of the positive gamma kernel is the scaled trigamma series. -/
theorem gamma_laplace_kernel_transform {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ s : ℝ in Ioi 0, Real.exp (-(t * s)) * gammaLaplaceKernel s a) =
      a ^ 2 * ∑' k : ℕ, (((1 + a * t + (k : ℝ)) ^ 2)⁻¹ : ℝ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (k : ℕ) (s : ℝ) : ℝ := s * Real.exp (-((t + ((k : ℝ) + 1) / a) * s))
  have Fint (k : ℕ) : Integrable (F k) μ :=
    exp_weighted_integrable (by positivity)
  have Fcoef (k : ℕ) :
      ∫ s, F k s ∂μ = a ^ 2 * (((1 + a * t + (k : ℝ)) ^ 2)⁻¹ : ℝ) := by
    change (∫ s : ℝ in Ioi 0, s * Real.exp (-((t + ((k : ℝ) + 1) / a) * s))) = _
    rw [exp_weighted_integral (by positivity)]
    have ht' : 0 < t + ((k : ℝ) + 1) / a := by positivity
    have hx' : 0 < 1 + a * t + (k : ℝ) := by positivity
    field_simp
    ring
  have hsx : Summable (fun k : ℕ => (((1 + a * t + (k : ℝ)) ^ 2)⁻¹ : ℝ)) := by
    have hs : Summable (fun k : ℕ => (((1 + (k : ℝ)) ^ 2)⁻¹ : ℝ)) := by
      have hp := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
      simpa only [one_div, Nat.cast_succ, add_comm] using
        (summable_nat_add_iff (f := fun k : ℕ => 1 / ((k : ℝ) ^ 2)) 1).mpr hp
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
    intro k
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have hat : 0 ≤ a * t := by positivity
    linarith
  have Fnorm (k : ℕ) : (∫ s, ‖F k s‖ ∂μ) = ∫ s, F k s ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity)]
  have FnormSum : Summable (fun k : ℕ => ∫ s, ‖F k s‖ ∂μ) := by
    simp_rw [Fnorm, Fcoef]
    exact hsx.mul_left _
  have point {s : ℝ} (hs : 0 < s) :
      (∑' k : ℕ, F k s) = Real.exp (-(t * s)) * gammaLaplaceKernel s a := by
    let z := Real.exp (-(s / a))
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hs ha))
    have Fform (k : ℕ) : F k s = (Real.exp (-(t * s)) * s * z) * z ^ k := by
      unfold F
      dsimp [z]
      rw [← Real.exp_nat_mul]
      calc
        _ = s * Real.exp (-(t * s) + -(s / a) + (k : ℝ) * -(s / a)) := by
          congr 1
          congr 1
          ring
        _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
    simp_rw [Fform]
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_of_pos hz0])]
    have hzInv : z = (Real.exp (s / a))⁻¹ := Real.exp_neg _
    have hpos : 1 < Real.exp (s / a) := Real.one_lt_exp_iff.mpr (div_pos hs ha)
    unfold gammaLaplaceKernel
    rw [hzInv]
    field_simp
  calc
    _ = ∫ s, (∑' k : ℕ, F k s) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      exact (point hs).symm
    _ = ∑' k : ℕ, ∫ s, F k s ∂μ := (integral_tsum_of_summable_integral_norm Fint FnormSum).symm
    _ = _ := by simp_rw [Fcoef, tsum_mul_left]
