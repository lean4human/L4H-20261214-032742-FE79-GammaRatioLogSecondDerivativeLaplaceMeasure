import Mathlib

open scoped BigOperators

noncomputable section

def gammaLaplaceKernel (s a : ℝ) : ℝ :=
  s / (Real.exp (s / a) - 1)

private theorem positive_denominator {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    0 < Real.exp (s / a) - 1 := by
  rw [sub_pos, Real.one_lt_exp_iff]
  positivity

theorem gamma_laplace_kernel_nonneg {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    0 ≤ gammaLaplaceKernel s a :=
  div_nonneg hs.le (positive_denominator hs ha).le

theorem gamma_laplace_kernel_le_parameter {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    gammaLaplaceKernel s a ≤ a := by
  apply (div_le_iff₀ (positive_denominator hs ha)).mpr
  have h := Real.add_one_le_exp (s / a)
  have hx := mul_le_mul_of_nonneg_left (show s / a ≤ Real.exp (s / a) - 1 by linarith) ha.le
  rwa [mul_div_cancel₀ _ ha.ne'] at hx

private theorem kernel_le_scaled {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    gammaLaplaceKernel s a ≤ (a / b) * gammaLaplaceKernel s b := by
  have hb := ha.trans_le hab
  have hw0 : 0 ≤ a / b := by positivity
  have hw1 : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have hconv := convexOn_exp.2 (Set.mem_univ (s / a)) (Set.mem_univ (0 : ℝ))
    hw0 hw1 (show a / b + (1 - a / b) = 1 by ring)
  have heq : (a / b) * (s / a) = s / b := by
    field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, heq] at hconv
  have hsub : Real.exp (s / b) - 1 ≤ (a / b) * (Real.exp (s / a) - 1) := by linarith
  unfold gammaLaplaceKernel
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (positive_denominator hs ha) (positive_denominator hs hb)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hsub hs.le]

theorem gamma_laplace_kernel_sum_le {ι : Type*} (T : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ T, 0 < x i) (hne : T.Nonempty) {s : ℝ} (hs : 0 < s) :
    (∑ i ∈ T, gammaLaplaceKernel s (x i)) ≤ gammaLaplaceKernel s (∑ i ∈ T, x i) := by
  let b := ∑ i ∈ T, x i
  have hb : 0 < b := Finset.sum_pos hx hne
  calc
    _ ≤ ∑ i ∈ T, (x i / b) * gammaLaplaceKernel s b :=
      Finset.sum_le_sum fun i hi => kernel_le_scaled hs (hx i hi)
        (Finset.single_le_sum (fun j hj => (hx j hj).le) hi)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, show ∑ i ∈ T, x i = b by rfl,
        div_self hb.ne', one_mul]

def gammaLaplaceDensity {m n : ℕ} (entries : Fin m → Fin n → ℝ) (rho s : ℝ) : ℝ :=
  (∑ i : Fin m, gammaLaplaceKernel s (∑ j : Fin n, entries i j)) +
  (∑ j : Fin n, gammaLaplaceKernel s (∑ i : Fin m, entries i j)) -
  rho * (∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j))

theorem gamma_laplace_density_measurable {m n : ℕ} (entries : Fin m → Fin n → ℝ) (rho : ℝ) :
    Measurable (gammaLaplaceDensity entries rho) := by
  unfold gammaLaplaceDensity gammaLaplaceKernel
  fun_prop

theorem gamma_laplace_density_nonneg {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {entries : Fin m → Fin n → ℝ} (he : ∀ i j, 0 < entries i j)
    {rho : ℝ} (hrho : rho ≤ 2) {s : ℝ} (hs : 0 < s) :
    0 ≤ gammaLaplaceDensity entries rho s := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  have row : (∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j)) ≤
      ∑ i : Fin m, gammaLaplaceKernel s (∑ j : Fin n, entries i j) :=
    Finset.sum_le_sum fun i _ => gamma_laplace_kernel_sum_le _ (fun j _ => he i j) Finset.univ_nonempty hs
  have col : (∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j)) ≤
      ∑ j : Fin n, gammaLaplaceKernel s (∑ i : Fin m, entries i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ =>
      gamma_laplace_kernel_sum_le _ (fun i _ => he i j) Finset.univ_nonempty hs
  have he0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gamma_laplace_kernel_nonneg hs (he i j)
  unfold gammaLaplaceDensity
  nlinarith only [row, col, mul_le_mul_of_nonneg_right hrho he0]

private theorem gamma_laplace_density_bounded {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {entries : Fin m → Fin n → ℝ} (he : ∀ i j, 0 < entries i j)
    (rho : ℝ) {s : ℝ} (hs : 0 < s) :
    gammaLaplaceDensity entries rho s ≤ (2 + |rho|) * (∑ i : Fin m, ∑ j : Fin n, entries i j) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let total := ∑ i : Fin m, ∑ j : Fin n, entries i j
  let sumKernel := ∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j)
  have hrow (i : Fin m) : 0 < ∑ j : Fin n, entries i j :=
    Finset.sum_pos (fun j _ => he i j) Finset.univ_nonempty
  have hcol (j : Fin n) : 0 < ∑ i : Fin m, entries i j :=
    Finset.sum_pos (fun i _ => he i j) Finset.univ_nonempty
  have rowUB : (∑ i : Fin m, gammaLaplaceKernel s (∑ j : Fin n, entries i j)) ≤ total :=
    Finset.sum_le_sum fun i _ => gamma_laplace_kernel_le_parameter hs (hrow i)
  have colUB : (∑ j : Fin n, gammaLaplaceKernel s (∑ i : Fin m, entries i j)) ≤ total := by
    unfold total
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => gamma_laplace_kernel_le_parameter hs (hcol j)
  have B0 : 0 ≤ sumKernel :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gamma_laplace_kernel_nonneg hs (he i j)
  have BUB : sumKernel ≤ total :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => gamma_laplace_kernel_le_parameter hs (he i j)
  unfold gammaLaplaceDensity
  change _ + _ - rho * sumKernel ≤ (2 + |rho|) * total
  nlinarith only [rowUB, colUB, mul_le_mul_of_nonneg_right (neg_le_abs rho) B0,
    mul_le_mul_of_nonneg_left BUB (abs_nonneg rho)]

open MeasureTheory in
theorem gamma_laplace_density_integrable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {entries : Fin m → Fin n → ℝ} (he : ∀ i j, 0 < entries i j)
    {rho : ℝ} (hrho : rho ≤ 2) {t : ℝ} (ht : 0 < t) :
    Integrable (fun s : ℝ => Real.exp (-(t * s)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun s => ENNReal.ofReal (gammaLaplaceDensity entries rho s))) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let w := gammaLaplaceDensity entries rho
  let C := (2 + |rho|) * (∑ i : Fin m, ∑ j : Fin n, entries i j)
  have hw := gamma_laplace_density_measurable entries rho
  have h0 : ∀ᵐ s ∂μ, s ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  change Integrable _ (μ.withDensity (fun s => ENNReal.ofReal (w s)))
  rw [integrable_withDensity_iff hw.ennreal_ofReal (by simp)]
  have expInt : Integrable (fun s : ℝ => Real.exp (-(t * s))) μ := by
    simpa [μ, IntegrableOn, neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  apply (expInt.const_mul C).mono'
  · exact (by fun_prop : Measurable (fun s => Real.exp (-(t * s)) * (ENNReal.ofReal (w s)).toReal)).aestronglyMeasurable
  · filter_upwards [h0] with s hs
    have hw0 : 0 ≤ w s := gamma_laplace_density_nonneg hm hn he hrho hs
    rw [ENNReal.toReal_ofReal hw0, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (gamma_laplace_density_bounded hm hn he rho hs) (Real.exp_pos _).le
