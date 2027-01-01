module
public import Resonant.Transversality.Onto

@[expose] public noncomputable section
namespace Corner.Transversality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y : E N} {D K U : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b k h r s t R C ε : ℝ} {u v w z : X B} {H : ℕ → ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : Z →L[ℝ] X B} {c : Z}


lemma source_bound {M : ℝ} (ha : 0 < a) (ha' : a ≤ R) (hu : ‖u‖ ≤ R) (hz : ‖z‖ ≤ M) :
    ‖source a u z‖ ≤ R*R + ‖gap B‖^2 + (R+M)^2 := by
  simp only [source,add_zero,pow_two]
  apply norm_sub_le_of_le
  · apply norm_add_le_of_le
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact mul_le_mul ha' hu (norm_nonneg _) (ha.le.trans ha')
    · exact norm_mul_le _ _
  · exact norm_mul_le_of_le (norm_sub_le_of_le hu hz) (norm_sub_le_of_le hu hz)

variable {A : ℕ → ℝ} {P W : ℕ → X B}

lemma limit_eq (ha : Tendsto A atTop (𝓝 a)) (hu : Tendsto W atTop (𝓝 u))
    (hz : Tendsto P atTop (𝓝 z)) (he : ∀ i, equation (A i) (W i) (P i) = 0) :
    equation a u z = 0 := by
  have h : Tendsto (fun i => equation (A i) (W i) (P i)) atTop (𝓝 (equation a u z)) := by
    unfold equation source
    exact (ha.smul hu).sub ((S B).continuous.continuousAt.tendsto.comp
      (((ha.smul hu).add tendsto_const_nhds).sub ((hu.sub hz).pow 2)))
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => (he i).symm)

theorem extract (ha : 0 < a) (ht : Tendsto A atTop (𝓝 a)) (hp : ∀ i, 0 < A i)
    (hz : Tendsto P atTop (𝓝 z)) (hb : ∀ i, ‖W i‖ ≤ R)
    (he : ∀ i, equation (A i) (W i) (P i) = 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, equation a u z = 0 ∧
      Tendsto (W ∘ σ) atTop (𝓝 u) := by
  obtain ⟨c,hc⟩ := ht.bddAbove_range
  obtain ⟨M,hM⟩ := hz.norm.bddAbove_range
  let b := max c R
  let d := b*b + ‖gap B‖^2 + (b+M)^2
  have hK := (S_compact B).isCompact_closure_image_closedBall d
  have hmem (i : ℕ) : A i • W i ∈ closure (S B '' closedBall 0 d) := by
    refine subset_closure ⟨source (A i) (W i) (P i),?_,(sub_eq_zero.mp (he i)).symm⟩
    rw [mem_closedBall,dist_zero_right]
    exact source_bound (hp i) ((hc (mem_range_self i)).trans (le_max_left _ _))
      ((hb i).trans (le_max_right _ _)) (hM (mem_range_self i))
  obtain ⟨w,_,σ,hσ,hw⟩ := hK.tendsto_subseq hmem
  have h := ht.comp hσ.tendsto_atTop
  have hx : Tendsto (W ∘ σ) atTop (𝓝 (a⁻¹ • w)) :=
    ((h.inv₀ ha.ne').smul hw).congr fun i => inv_smul_smul₀ (hp _).ne' _
  exact ⟨σ,hσ,_,limit_eq h hx (hz.comp hσ.tendsto_atTop) (fun i => he _),hx⟩

/-- Compact restrictions for transversality need only a bound on the solution in C⁰
and a positive separation from the mean on the open set of test functions. -/
def block (k b R : ℝ) (U : Set (E N)) (z : X B) :=
  {q : X B × ℝ | q.2 ∈ Icc R⁻¹ R ∧ k*q.2+b ∈ Icc R⁻¹ R ∧ ‖q.1‖ ≤ R ∧
    (∀ x : B.d.closed, ↑x ∈ U → R⁻¹ ≤ (q.1-z) x) ∧ path k b z q = 0}

lemma block_compact (hR : 0 < R) (hz : Tendsto P atTop (𝓝 z))
    {Q : ℕ → X B × ℝ} (hh : ∀ i, Q i ∈ block k b R U (P i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q ∈ block k b R U z, Tendsto (Q ∘ σ) atTop (𝓝 q) := by
  obtain ⟨t,ht,σ,hσ,ht'⟩ := isCompact_Icc.tendsto_subseq (x := fun i => (Q i).2)
    (fun i => (hh i).1)
  have ha : Tendsto (fun i => k*(Q (σ i)).2+b) atTop (𝓝 (k*t+b)) :=
    (tendsto_const_nhds.mul ht').add tendsto_const_nhds
  have ha' : k*t+b ∈ Icc R⁻¹ R := isClosed_Icc.mem_of_tendsto ha
    (Eventually.of_forall fun i => (hh _).2.1)
  obtain ⟨τ,hτ,u,hu,hu'⟩ := extract ((inv_pos.mpr hR).trans_le ha'.1) ha
    (fun i => (inv_pos.mpr hR).trans_le (hh _).2.1.1) (hz.comp hσ.tendsto_atTop)
    (W := fun i => (Q (σ i)).1) (fun i => (hh _).2.2.1) (fun i => (hh _).2.2.2.2)
  refine ⟨σ ∘ τ,hσ.comp hτ,(u,t),⟨ht,ha',?_,?_,hu⟩,hu'.prodMk_nhds (ht'.comp hτ.tendsto_atTop)⟩
  · exact le_of_tendsto hu'.norm (Eventually.of_forall fun i => (hh _).2.2.1)
  · intro x hx
    have hx' := hu'.sub (hz.comp (hσ.comp hτ).tendsto_atTop)
    exact ge_of_tendsto ((ContinuousMap.evalCLM (M := ℝ) ℝ x).continuous.continuousAt.tendsto.comp hx')
      (Eventually.of_forall fun i => (hh _).2.2.2.1 x hx)

end Corner.Transversality
