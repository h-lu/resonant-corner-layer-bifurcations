module
public import Resonant.Physical.Compact

/-! Density of the embedding and infinite dimension in the actual measure.
The proof of infinite dimension uses disjoint open annuli inside Ω. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N}

lemma dense_J (hd : Geometry d) : DenseRange (J hd) := by
  have := hd.finite
  let R := LinearMap.range (J hd).toLinearMap
  have he : Rᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    change g = 0
    apply Lp.ext
    have hi : Integrable g (volume.restrict d.Ω) := (Lp.memLp g).integrable (by norm_num)
    refine EventuallyEq.trans (ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable ?_)
      (Lp.coeFn_zero ℝ 2 (volume.restrict d.Ω)).symm
    intro f hf _
    obtain ⟨u,hu⟩ := classical hd (f := f) fun _ _ => (hf.of_le (by simp)).contDiffAt
    have hh := (R.mem_orthogonal g).mp hg (J hd u) ⟨u,rfl⟩
    rw [J_val,inner_ae hu.1 EventuallyEq.rfl] at hh
    exact hh
  have ht : R.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,he,Submodule.bot_orthogonal_eq_top]
  change Dense (R : Set (H d))
  rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,ht,Submodule.top_coe]

lemma annuli (hd : Geometry d) :
    ∃ S : ℕ → Set (E N), (∀ n, IsOpen (S n) ∧ (S n).Nonempty ∧ S n ⊆ d.Ω) ∧
      ∀ i j, i ≠ j → S i ∩ S j = ∅ := by
  obtain ⟨x,hx⟩ := hd.interior_nonempty
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hd.isOpen.mem_nhds hx)
  let R (n : ℕ) := r/((n:ℝ)+1)
  have hpos (n) : 0 < R n := by unfold R; positivity
  have hr' : StrictAnti R := by
    intro m n hmn
    exact div_lt_div_of_pos_left hr (by positivity) (by gcongr)
  let S (n : ℕ) := {y | R (n+1) < dist y x ∧ dist y x < R n}
  refine ⟨S,fun n => ?_,fun i j hij => ?_⟩
  · have hlt := hr' (Nat.lt_succ_self n)
    refine ⟨(isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const),?_,fun y hy => h ?_⟩
    · obtain ⟨t,ht,ht'⟩ := exists_between hlt
      let i : Fin N := ⟨0,hd.nontrivialDim⟩
      have he : ‖standard i‖ = 1 := by simp [standard]
      refine ⟨x + t • standard i,?_⟩
      have he' : dist (x + t • standard i) x = t := by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,
          Real.norm_eq_abs,abs_of_pos ((hpos _).trans ht)]
      exact ⟨ht.trans_eq he'.symm,he'.trans_lt ht'⟩
    · have hh : R n ≤ r := by simpa [R] using hr'.antitone (Nat.zero_le n)
      exact (hy.2.trans_le hh : dist y x < r)
  · apply eq_empty_of_forall_notMem
    rintro y ⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩
    rcases lt_or_gt_of_ne hij with h|h
    · exact hi.not_ge (hj'.le.trans (hr'.antitone h))
    · exact hj.not_ge (hi'.le.trans (hr'.antitone h))

lemma infinite_index (hd : Geometry d) {ι : Type*} (b : HilbertBasis ι ℝ (H d)) : Infinite ι := by
  classical
  have := hd.finite
  obtain ⟨S,hs,he⟩ := annuli hd
  let μ : Measure (E N) := volume.restrict d.Ω
  have hm (n) := (hs n).1.measurableSet
  have hf (n) : μ (S n) ≠ ⊤ := measure_ne_top _ _
  let F (n) := indicatorConstLp 2 (hm n) (hf n) (1 : ℝ)
  have hinner (i j) : ⟪F i,F j⟫ = μ.real (S i ∩ S j) := by
    simpa using (L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℝ) (hm i) (hm j)
      (hf i) (hf j))
  have h₁ (i) : F i ≠ 0 := by
    have hp : 0 < μ (S i) := by
      rw [show μ = volume.restrict d.Ω from rfl,Measure.restrict_apply (hm i),
        inter_eq_left.mpr (hs i).2.2]
      exact (hs i).1.measure_pos volume (hs i).2.1
    have h := hinner i i
    rw [inter_self] at h
    intro hz
    rw [hz,inner_zero_left] at h
    exact (ENNReal.toReal_pos hp.ne' (hf i)).ne h
  have ho : LinearIndependent ℝ F := linearIndependent_of_ne_zero_of_inner_eq_zero h₁
    (fun i j hij => by simp [hinner,he i j hij])
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite ι
  let := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  have := ho.finite
  exact _root_.not_finite ℕ

end Corner.Physical
