import Mathlib

open Filter Set
open scoped BigOperators Topology

noncomputable section

private def logGammaTerm (k : ℕ) (x : ℝ) : ℝ :=
  ((k : ℝ) + 1)⁻¹ - (x + ((k : ℝ) + 1))⁻¹

private def logGammaFirst (x : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant - x⁻¹ + ∑' k, logGammaTerm k x

private def logGammaApprox (n : ℕ) (x : ℝ) : ℝ :=
  (Real.log n - harmonic n) - x⁻¹ + ∑ k ∈ Finset.range n, logGammaTerm k x

private theorem norm_log_gamma_term {x M : ℝ} (hx : 0 < x) (hM : x < M) (k : ℕ) :
    ‖logGammaTerm k x‖ ≤ M * (((k : ℝ) + 1) ^ 2)⁻¹ := by
  let a := (k : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hax : 0 < x + a := add_pos hx ha
  have hterm : logGammaTerm k x = x / (a * (x + a)) := by
    unfold logGammaTerm
    change a⁻¹ - (x + a)⁻¹ = _
    field_simp
    ring
  rw [hterm, Real.norm_eq_abs, abs_of_pos (div_pos hx (mul_pos ha hax)), ← div_eq_mul_inv]
  have hcompare : a ^ 2 ≤ a * (x + a) := by nlinarith
  refine (div_le_div_of_nonneg_left hx.le (sq_pos_of_pos ha) hcompare).trans ?_
  exact div_le_div_of_nonneg_right hM.le (by positivity)

private theorem summable_square_inv :
    Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) := by
  have h : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun k : ℕ =>
    ((k : ℝ) ^ 2)⁻¹) 1).mpr h

private theorem log_gamma_approx_derivative {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasDerivAt (fun y => Real.BohrMollerup.logGammaSeq y n) (logGammaApprox n x) x := by
  have hpart (k : ℕ) :
      HasDerivAt (fun y : ℝ => Real.log (y + k)) ((x + k)⁻¹) x := by
    simpa only [id_eq, one_div] using
      (hasDerivAt_id x |>.add_const (k : ℝ)).log (by positivity : x + (k : ℝ) ≠ 0)
  have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (fun k _ => hpart k)
  have h := ((hasDerivAt_id x).mul_const (Real.log n)).add_const (Real.log (n.factorial : ℝ))
  have heq : Real.log n - ∑ k ∈ Finset.range (n + 1), (x + k)⁻¹ = logGammaApprox n x := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    unfold logGammaApprox logGammaTerm harmonic
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_one, Finset.sum_sub_distrib]
    ring
  have hsum' := h.sub hsum
  rw [one_mul, heq] at hsum'
  exact hsum'

private theorem log_gamma_first_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (Real.Gamma y)) (logGammaFirst x) x := by
  let M := x + 1
  let U := Ioo 0 M
  have hxU : x ∈ U := ⟨hx, by dsimp [M]; linarith⟩
  have hunifTerms : TendstoUniformlyOn (fun n y => ∑ k ∈ Finset.range n, logGammaTerm k y)
      (fun y => ∑' k, logGammaTerm k y) atTop U :=
    tendstoUniformlyOn_tsum_nat (summable_square_inv.mul_left M)
      fun k y hy => norm_log_gamma_term hy.1 hy.2 k
  have hconst : Tendsto (fun n : ℕ => Real.log n - harmonic n) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    simpa only [neg_sub] using Real.tendsto_harmonic_sub_log.neg
  have hconstU := hconst.tendstoUniformlyOn_const U
  have hinv : TendstoUniformlyOn (fun _ : ℕ => fun y : ℝ => y⁻¹) (fun y => y⁻¹) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  have hunif : TendstoUniformlyOn logGammaApprox logGammaFirst atTop U := by
    exact (hconstU.sub hinv).add hunifTerms
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif
    (Eventually.of_forall fun n y hy => log_gamma_approx_derivative hy.1 n)
    (fun y hy => Real.BohrMollerup.tendsto_log_gamma hy.1) hxU

private theorem log_gamma_derivative_has_series_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt logGammaFirst (∑' n : ℕ, ((x + n) ^ 2)⁻¹) x := by
  let U := Ioi (0 : ℝ)
  have hxU : x ∈ U := hx
  have hdiff (k : ℕ) (y : ℝ) (hy : y ∈ U) :
      HasDerivAt (logGammaTerm k) (((y + (k : ℝ) + 1) ^ 2)⁻¹) y := by
    have hy' : 0 < y := hy
    have hpos : 0 < y + ((k : ℝ) + 1) := by positivity
    have h := ((hasDerivAt_id y).add_const ((k : ℝ) + 1)).inv hpos.ne'
    have hh := (hasDerivAt_const y (((k : ℝ) + 1)⁻¹)).sub h
    change HasDerivAt (fun z : ℝ => ((k : ℝ) + 1)⁻¹ - (z + ((k : ℝ) + 1))⁻¹)
      (0 - (-1 / (y + ((k : ℝ) + 1)) ^ 2)) y at hh
    change HasDerivAt (fun z : ℝ => ((k : ℝ) + 1)⁻¹ - (z + ((k : ℝ) + 1))⁻¹)
      (((y + (k : ℝ) + 1) ^ 2)⁻¹) y
    simpa only [zero_sub, neg_div, neg_neg, one_div, add_assoc] using hh
  have hbd (k : ℕ) (y : ℝ) (hy : y ∈ U) :
      ‖(((y + (k : ℝ) + 1) ^ 2)⁻¹ : ℝ)‖ ≤ (((k : ℝ) + 1) ^ 2)⁻¹ := by
    have hy' : 0 < y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    have hz : (k : ℝ) + 1 ≤ y + (k : ℝ) + 1 := by linarith
    exact pow_le_pow_left₀ (by positivity) hz 2
  have hsx := summable_square_inv.mul_left (x + 1) |>.of_norm_bounded
    (fun k => norm_log_gamma_term hx (by linarith) k)
  have hds := hasDerivAt_tsum_of_isPreconnected summable_square_inv isOpen_Ioi
    (convex_Ioi _).isPreconnected hdiff hbd hxU hsx hxU
  have hbase := (hasDerivAt_const x (-Real.eulerMascheroniConstant)).sub
    ((hasDerivAt_id x).inv hx.ne')
  have hfull : HasDerivAt logGammaFirst (∑' k : ℕ, ((x + (k : ℝ)) ^ 2)⁻¹) x := by
    have hsumable : Summable (fun k : ℕ => (((x + (k : ℝ) + 1) ^ 2)⁻¹ : ℝ)) :=
      summable_square_inv.of_norm_bounded (fun k => hbd k x hxU)
    have htail : (∑' k : ℕ, ((x + (k : ℝ) + 1) ^ 2)⁻¹) + (x ^ 2)⁻¹ =
        ∑' k : ℕ, ((x + (k : ℝ)) ^ 2)⁻¹ := by
      have hsumAll : Summable (fun k : ℕ => (((x + (k : ℝ)) ^ 2)⁻¹ : ℝ)) :=
        (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hsumable)
      rw [add_comm]
      simpa only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, add_assoc] using hsumAll.tsum_eq_zero_add.symm
    have hh := hbase.add hds
    change HasDerivAt logGammaFirst
      (0 - (-1 / x ^ 2) + ∑' k : ℕ, (((x + (k : ℝ) + 1) ^ 2)⁻¹ : ℝ)) x at hh
    simpa only [zero_sub, neg_div, neg_neg, one_div, add_comm (x ^ 2)⁻¹, htail] using hh
  exact hfull

private theorem affine_log_gamma_first {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun u => Real.log (Real.Gamma (1 + a * u)))
      (logGammaFirst (1 + a * t) * a) t := by
  have hlin : HasDerivAt (fun u : ℝ => 1 + a * u) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_add 1
  exact (log_gamma_first_derivative (show 0 < 1 + a * t by positivity)).comp t hlin

theorem affine_log_gamma_second {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (deriv fun u => Real.log (Real.Gamma (1 + a * u)))
      (a ^ 2 * ∑' n : ℕ, ((1 + a * t + n) ^ 2)⁻¹) t := by
  have hlin : HasDerivAt (fun u : ℝ => 1 + a * u) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_add 1
  have hx : 0 < 1 + a * t := by positivity
  have h := ((log_gamma_derivative_has_series_derivative hx).comp t hlin).mul_const a
  have hevent : (fun u => logGammaFirst (1 + a * u) * a) =ᶠ[𝓝 t]
      (deriv fun u => Real.log (Real.Gamma (1 + a * u))) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact (affine_log_gamma_first ha hu).deriv.symm
  have hh := h.congr_of_eventuallyEq hevent.symm
  convert hh using 1
  ring
