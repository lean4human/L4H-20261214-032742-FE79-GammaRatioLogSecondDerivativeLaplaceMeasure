import Target
import GammaLaplaceIntegral

open Filter MeasureTheory Set
open scoped BigOperators Topology


private noncomputable def gammaLogTerm (a t : ℝ) : ℝ := Real.log (Real.Gamma (1 + a * t))

private theorem term_differentiable {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    DifferentiableAt ℝ (gammaLogTerm a) t := by
  have hpos : 0 < 1 + a * t := by positivity
  have hinner : DifferentiableAt ℝ (fun u : ℝ => Real.Gamma (1 + a * u)) t := by
    apply (Real.differentiableAt_Gamma (fun m => ?_)).comp t (by fun_prop)
    have hm : 0 ≤ (m : ℝ) := by positivity
    linarith
  exact hinner.log (Real.Gamma_pos_of_pos hpos).ne'

private theorem gammaKernel_integrable {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => Real.exp (-(t * s)) * gammaLaplaceKernel s a) (Ioi 0) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hExp : Integrable (fun s : ℝ => Real.exp (-(t * s))) μ := by
    simpa [μ, IntegrableOn, neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
  change Integrable _ μ
  apply (hExp.mul_const a).mono'
  · exact (by unfold gammaLaplaceKernel; fun_prop :
      Measurable (fun s : ℝ => Real.exp (-(t * s)) * gammaLaplaceKernel s a)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have h0 := gamma_laplace_kernel_nonneg hs ha
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
    exact mul_le_mul_of_nonneg_left (gamma_laplace_kernel_le_parameter hs ha) (Real.exp_pos _).le

private theorem affine_term_integral {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (deriv (gammaLogTerm a))
      (∫ s : ℝ in Ioi 0, Real.exp (-(t * s)) * gammaLaplaceKernel s a) t := by
  rw [gamma_laplace_kernel_transform ha ht]
  exact affine_log_gamma_second ha ht

theorem wishpool_solution : wishpool_target_prop := by
  intro m n hm hn entries he rho hrho
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let α : Fin m → ℝ := fun i => ∑ j : Fin n, entries i j
  let β : Fin n → ℝ := fun j => ∑ i : Fin m, entries i j
  let ratio (t : ℝ) : ℝ :=
    ((∏ i : Fin m, Real.Gamma (1 + α i * t)) *
       (∏ j : Fin n, Real.Gamma (1 + β j * t))) /
       Real.rpow (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + entries i j * t)) rho
  let w := gammaLaplaceDensity entries rho
  let μ := volume.restrict (Ioi (0 : ℝ))
  let σ := μ.withDensity (fun s => ENNReal.ofReal (w s))
  change Measurable w ∧ (∀ s : ℝ, 0 < s → 0 ≤ w s) ∧ ∀ t : ℝ, 0 < t →
    Integrable (fun s : ℝ => Real.exp (-(t * s))) σ ∧
    iteratedDeriv 2 (fun x => Real.log (ratio x)) t =
      ∫ s : ℝ, Real.exp (-(t * s)) ∂σ
  have hα (i : Fin m) : 0 < α i :=
    Finset.sum_pos (fun j _ => he i j) Finset.univ_nonempty
  have hβ (j : Fin n) : 0 < β j :=
    Finset.sum_pos (fun i _ => he i j) Finset.univ_nonempty
  let L := gammaLogTerm
  let logSum (u : ℝ) : ℝ :=
    (∑ i : Fin m, L (α i) u) + (∑ j : Fin n, L (β j) u) -
      rho * (∑ i : Fin m, ∑ j : Fin n, L (entries i j) u)
  let D (u : ℝ) : ℝ :=
    (∑ i : Fin m, deriv (L (α i)) u) + (∑ j : Fin n, deriv (L (β j)) u) -
      rho * (∑ i : Fin m, ∑ j : Fin n, deriv (L (entries i j)) u)
  have eq_logSum (u : ℝ) (hu : 0 < u) : Real.log (ratio u) = logSum u := by
    have hp (a : ℝ) (ha : 0 < a) : 0 < Real.Gamma (1 + a * u) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpr : 0 < ∏ i : Fin m, Real.Gamma (1 + α i * u) :=
      Finset.prod_pos fun i _ => hp _ (hα i)
    have hpc : 0 < ∏ j : Fin n, Real.Gamma (1 + β j * u) :=
      Finset.prod_pos fun j _ => hp _ (hβ j)
    have hpe (i : Fin m) : 0 < ∏ j : Fin n, Real.Gamma (1 + entries i j * u) :=
      Finset.prod_pos fun j _ => hp _ (he i j)
    have hpd : 0 < ∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + entries i j * u) :=
      Finset.prod_pos fun i _ => hpe i
    dsimp only [ratio, logSum, L, gammaLogTerm]
    change Real.log (((∏ i : Fin m, Real.Gamma (1 + α i * u)) *
      (∏ j : Fin n, Real.Gamma (1 + β j * u))) /
      (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + entries i j * u)) ^ rho) = _
    rw [Real.log_div (mul_pos hpr hpc).ne' (Real.rpow_pos_of_pos hpd _).ne',
      Real.log_mul hpr.ne' hpc.ne', Real.log_rpow hpd,
      Real.log_prod (fun i _ => (hp _ (hα i)).ne'),
      Real.log_prod (fun j _ => (hp _ (hβ j)).ne'),
      Real.log_prod (fun i _ => (hpe i).ne')]
    simp_rw [Real.log_prod (fun j _ => (hp _ (he _ j)).ne')]
  have logSum_deriv (u : ℝ) (hu : 0 < u) : HasDerivAt logSum (D u) u := by
    have row := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) (fun i _ =>
      (term_differentiable (hα i) hu).hasDerivAt)
    have col := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ =>
      (term_differentiable (hβ j) hu).hasDerivAt)
    have entry (i : Fin m) := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ =>
      (term_differentiable (he i j) hu).hasDerivAt)
    have total := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) (fun i _ => entry i)
    exact (row.add col).sub (total.const_mul rho)
  refine ⟨gamma_laplace_density_measurable entries rho,
    fun s hs => gamma_laplace_density_nonneg hm hn he hrho hs, fun t ht => ?_⟩
  refine ⟨gamma_laplace_density_integrable hm hn he hrho ht, ?_⟩
  let E (s : ℝ) := Real.exp (-(t * s))
  let J (a : ℝ) : ℝ := ∫ s : ℝ in Ioi 0, E s * gammaLaplaceKernel s a
  let v := (∑ i : Fin m, J (α i)) + (∑ j : Fin n, J (β j)) -
    rho * (∑ i : Fin m, ∑ j : Fin n, J (entries i j))
  have deriv_D : HasDerivAt D v t := by
    have row := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) (fun i _ =>
      affine_term_integral (hα i) ht)
    have col := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ =>
      affine_term_integral (hβ j) ht)
    have entry (i : Fin m) := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ =>
      affine_term_integral (he i j) ht)
    have total := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) (fun i _ => entry i)
    exact (row.add col).sub (total.const_mul rho)
  have eq_deriv : (deriv fun u => Real.log (ratio u)) =ᶠ[𝓝 t] D := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hEq : (fun z => Real.log (ratio z)) =ᶠ[𝓝 u] logSum := by
      filter_upwards [Ioi_mem_nhds hu] with z hz
      exact eq_logSum z hz
    exact hEq.deriv_eq.trans (logSum_deriv u hu).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, eq_deriv.deriv_eq, deriv_D.deriv]
  have wMeas : Measurable w := gamma_laplace_density_measurable entries rho
  have hμ : ∀ᵐ s ∂μ, 0 < s := ae_restrict_mem measurableSet_Ioi
  change v = ∫ s, E s ∂σ
  rw [show σ = μ.withDensity (fun s => ENNReal.ofReal (w s)) by rfl,
    integral_withDensity_eq_integral_toReal_smul wMeas.ennreal_ofReal (by simp)]
  trans ∫ s, E s * w s ∂μ
  · let K (a s : ℝ) := E s * gammaLaplaceKernel s a
    have row (i : Fin m) : Integrable (K (α i)) μ := gammaKernel_integrable (hα i) ht
    have col (j : Fin n) : Integrable (K (β j)) μ := gammaKernel_integrable (hβ j) ht
    have entry (i : Fin m) (j : Fin n) : Integrable (K (entries i j)) μ :=
      gammaKernel_integrable (he i j) ht
    have rows : Integrable (fun s => ∑ i : Fin m, K (α i) s) μ :=
      integrable_finsetSum _ fun i _ => row i
    have cols : Integrable (fun s => ∑ j : Fin n, K (β j) s) μ :=
      integrable_finsetSum _ fun j _ => col j
    have across (i : Fin m) : Integrable (fun s => ∑ j : Fin n, K (entries i j) s) μ :=
      integrable_finsetSum _ fun j _ => entry i j
    have allEntries : Integrable (fun s => ∑ i : Fin m, ∑ j : Fin n, K (entries i j) s) μ :=
      integrable_finsetSum _ fun i _ => across i
    have eqK (s : ℝ) :
        E s * w s = (∑ i : Fin m, K (α i) s) + (∑ j : Fin n, K (β j) s) -
          rho * (∑ i : Fin m, ∑ j : Fin n, K (entries i j) s) := by
      dsimp [w, gammaLaplaceDensity, K, α, β]
      simp only [← Finset.mul_sum]
      ring
    simp_rw [eqK]
    have hs := integral_sub (rows.add cols) (allEntries.const_mul rho)
    simp only [Pi.add_apply] at hs
    rw [hs, integral_add rows cols,
      integral_finsetSum _ (fun i _ => row i), integral_finsetSum _ (fun j _ => col j),
      integral_const_mul, integral_finsetSum _ (fun i _ => across i)]
    simp_rw [integral_finsetSum _ (fun j _ => entry _ j)]
    rfl
  · apply integral_congr_ae
    filter_upwards [hμ] with s hs
    rw [ENNReal.toReal_ofReal (gamma_laplace_density_nonneg hm hn he hrho hs)]
    change E s * w s = gammaLaplaceDensity entries rho s * E s
    exact mul_comm _ _
