import Target

open Filter Topology

theorem Ycz.shiftedPsi_continuous : ContinuousAt (fun x : ℝ => yczPsi (x + 1 / 2)) 0 := by
  have gammaDiff : ContDiffAt ℝ 2 Real.Gamma (1 / 2) := by
    have hd : DifferentiableOn ℂ Complex.Gamma {z | 0 < z.re} := by
      intro z hz
      refine (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      change 0 < z.re at hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hopen : IsOpen {z : ℂ | 0 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have ha := hd.analyticAt (hopen.mem_nhds (by norm_num : ((1 / 2 : ℝ) : ℂ) ∈ _))
    exact (ha.contDiffAt (n := 2)).real_of_complex
  have hψ : ContinuousAt yczPsi (1 / 2) := by
    unfold yczPsi
    exact (gammaDiff.derivWithin (m := 1) (by norm_num)).continuousAt.div gammaDiff.continuousAt
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
  exact hψ.comp_of_eq (by fun_prop) (by simp)

theorem Ycz.evenSum_split {m : ℕ} (a : Fin (m + 1) → ℝ) (x : ℝ) :
    (∑ k : Fin (m + 1), a k * x ^ (2 * (k : ℕ))) =
      a 0 + x ^ 2 * ∑ k : Fin m, a k.succ * x ^ (2 * (k : ℕ)) := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, mul_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.mul_add, pow_add]
  ring

theorem Ycz.negative_impossible (n : ℕ) (a : Fin (n + 2) → ℝ)
    (b : Fin (n + 1) → ℝ) (hm : yczCompletelyMonotone (yczF n a b)) :
    0 ≤ a 0 := by
  by_contra! hneg
  have hψ : Tendsto (fun x : ℝ => yczPsi (x + 1 / 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (yczPsi (1 / 2))) := by
    have h := Ycz.shiftedPsi_continuous.continuousWithinAt (s := Set.Ioi (0 : ℝ))
    change Tendsto _ _ (𝓝 _) at h
    simpa only [zero_add] using h
  have hR : Tendsto yczR (𝓝[>] (0 : ℝ)) atTop := by
    unfold yczR
    simpa only [Function.comp_apply, sub_eq_add_neg, add_comm] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_add hψ
  have hA : Tendsto (fun x : ℝ => ∑ k : Fin (n + 2), a k * x ^ (2 * (k : ℕ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (a 0)) := by
    have hc : Continuous (fun x : ℝ => ∑ k : Fin (n + 2), a k * x ^ (2 * (k : ℕ))) :=
      continuous_finsetSum _ (fun _ _ => by fun_prop)
    have h := hc.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    change Tendsto _ _ (𝓝 _) at h
    simpa only [Ycz.evenSum_split a 0, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] using h
  have hB : Continuous (fun x : ℝ => ∑ k : Fin (n + 1), b k * x ^ (2 * (k : ℕ))) :=
    continuous_finsetSum _ (fun _ _ => by fun_prop)
  have hF : Tendsto (yczF n a b) (𝓝[>] (0 : ℝ)) atBot := by
    unfold yczF
    simpa only [sub_eq_add_neg, Pi.neg_apply] using
      (hR.atTop_mul_neg hneg hA).atBot_add hB.neg.continuousAt.continuousWithinAt
  have h := (tendsto_atBot.1 hF) (-1)
  have hp : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨x, hle, hx⟩ := (h.and hp).exists
  have hnonneg : 0 ≤ yczF n a b x := by simpa using hm.2 0 x hx
  linarith

theorem Ycz.zero_derivative (n : ℕ) (a : Fin (n + 2) → ℝ) (b : Fin (n + 1) → ℝ)
    (ha : a 0 = 0) : HasDerivAt (yczF n a b) 0 0 := by
  let A (x : ℝ) := ∑ k : Fin (n + 1), a k.succ * x ^ (2 * (k : ℕ))
  let B (x : ℝ) := ∑ k : Fin n, b k.succ * x ^ (2 * (k : ℕ))
  have hA : Continuous A := continuous_finsetSum _ (fun _ _ => by fun_prop)
  have hB : Continuous B := continuous_finsetSum _ (fun _ _ => by fun_prop)
  have hform (x : ℝ) : yczF n a b x = (yczPsi (x + 1 / 2) - Real.log x) *
      (x ^ 2 * A x) - (b 0 + x ^ 2 * B x) := by
    unfold yczF
    rw [Ycz.evenSum_split a x, Ycz.evenSum_split b x, ha, zero_add]
    rfl
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : ContinuousAt
      (fun x : ℝ => (x * yczPsi (x + 1 / 2) - x * Real.log x) * A x - x * B x) 0 :=
    ((continuous_id.continuousAt.mul Ycz.shiftedPsi_continuous).sub
      Real.continuous_mul_log.continuousAt |>.mul hA.continuousAt).sub
      (continuous_id.continuousAt.mul hB.continuousAt)
  have ht : Tendsto
      (fun x : ℝ => (x * yczPsi (x + 1 / 2) - x * Real.log x) * A x - x * B x)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := hlim.continuousWithinAt (s := {0}ᶜ)
    change Tendsto _ _ (𝓝 _) at h
    simpa only [zero_mul, sub_zero] using h
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with x hx
  have hx' : x ≠ 0 := hx
  simp only [zero_add, smul_eq_mul, hform x, hform (0 : ℝ), zero_pow (by decide : 2 ≠ 0),
    zero_mul, mul_zero, add_zero]
  field_simp
  ring

theorem Ycz.eq_on_pos_of_zero (n : ℕ) (a : Fin (n + 2) → ℝ) (b : Fin (n + 1) → ℝ)
    (hm : yczCompletelyMonotone (yczF n a b)) (ha : a 0 = 0) :
    ∀ x y : ℝ, 0 < x → 0 < y → yczF n a b x = yczF n a b y := by
  let f := yczF n a b
  have hs : ∀ x ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 f x := fun x hx =>
    (hm.1.contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (by norm_num)
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x :=
    fun x hx => (hs x hx).differentiableAt (by norm_num)
  have hdd : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv f) x :=
    fun x hx => ((hs x hx).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), deriv f x ≤ 0 := by
    intro x hx
    have h := hm.2 1 x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn
      ((hs x hx).of_le (by norm_num)) hx, iteratedDeriv_one] at h
    simpa using h
  have hderiv2 : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv^[2] f x := by
    intro x hx
    have h := hm.2 2 x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn (hs x hx) hx,
      iteratedDeriv_eq_iterate] at h
    simpa using h
  have hz : HasDerivAt f 0 0 := Ycz.zero_derivative n a b ha
  have hdClosed : ∀ x ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f x := by
    intro x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with h | h
    · exact h ▸ hz.differentiableAt
    · exact hd x h
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) f := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0)
      (fun x hx => (hdClosed x hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
    · rw [interior_Ici]
      exact fun x hx => (hd x hx).differentiableWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hdd x hx).differentiableWithinAt
    · simpa only [interior_Ici] using hderiv2
  have hdz : ∀ x ∈ Set.Ioi (0 : ℝ), deriv f x = 0 := by
    intro x hx
    have h := hconv.monotoneOn_deriv hdClosed (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_of_lt hx)) (le_of_lt hx)
    rw [hz.deriv] at h
    exact le_antisymm (hderiv x hx) h
  intro x y hx hy
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun z hz => (hd z hz).differentiableWithinAt) (fun z hz => hdz z hz) hx hy

theorem wishpool_solution : wishpool_target_prop := by
  intro n a b
  constructor
  · rintro ⟨hm, c, hc, hlim⟩
    by_contra! ha
    have haz := le_antisymm ha (Ycz.negative_impossible n a b hm)
    have heq := Ycz.eq_on_pos_of_zero n a b hm haz
    have hpow : Tendsto (fun x : ℝ => x ^ (2 * n + 4)) atTop atTop :=
      tendsto_pow_atTop (by omega)
    have hzero : Tendsto (yczF n a b) atTop (𝓝 0) := by
      have ht := hlim.mul (tendsto_inv_atTop_zero.comp hpow)
      simp only [mul_zero] at ht
      apply ht.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Function.comp_apply]
      field_simp [ne_of_gt hx]
    have hconst : (fun _ : ℝ => yczF n a b 1) =ᶠ[atTop] yczF n a b := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact heq 1 x (by norm_num) hx
    have hv : yczF n a b 1 = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) hzero
    apply hc
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← heq 1 x (by norm_num) hx, hv, mul_zero]
  · rintro ⟨hm, x, hx, y, hy, hxy⟩
    by_contra! ha
    have haz := le_antisymm ha (Ycz.negative_impossible n a b hm)
    exact hxy (Ycz.eq_on_pos_of_zero n a b hm haz x y hx hy)
