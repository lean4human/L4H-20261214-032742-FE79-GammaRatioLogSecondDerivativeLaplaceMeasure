import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (entries : Fin m → Fin n → ℝ), (∀ i j, 0 < entries i j) →
      ∀ (rho : ℝ), rho ≤ 2 →
        let rowSum : Fin m → ℝ := fun i =>
          Finset.univ.sum (fun j : Fin n => entries i j)
        let colSum : Fin n → ℝ := fun j =>
          Finset.univ.sum (fun i : Fin m => entries i j)
        let ratio : ℝ → ℝ := fun t =>
          ((Finset.univ.prod (fun i : Fin m => Real.Gamma (1 + rowSum i * t))) *
            (Finset.univ.prod (fun j : Fin n => Real.Gamma (1 + colSum j * t)))) /
            Real.rpow
              (Finset.univ.prod (fun i : Fin m =>
                Finset.univ.prod (fun j : Fin n => Real.Gamma (1 + entries i j * t)))) rho
        let kernel : ℝ → ℝ → ℝ := fun a s => s / (Real.exp (s / a) - 1)
        let density : ℝ → ℝ := fun s =>
          (Finset.univ.sum (fun i : Fin m => kernel (rowSum i) s)) +
            (Finset.univ.sum (fun j : Fin n => kernel (colSum j) s)) -
            rho * (Finset.univ.sum (fun i : Fin m =>
              Finset.univ.sum (fun j : Fin n => kernel (entries i j) s)))
        let sigma :=
          (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).withDensity
            (fun s => ENNReal.ofReal (density s))
        Measurable density ∧
          (∀ s : ℝ, 0 < s → 0 ≤ density s) ∧
          ∀ t : ℝ, 0 < t →
            MeasureTheory.Integrable (fun s : ℝ => Real.exp (-(t * s))) sigma ∧
              iteratedDeriv 2 (fun x => Real.log (ratio x)) t =
                MeasureTheory.integral sigma (fun s : ℝ => Real.exp (-(t * s)))
