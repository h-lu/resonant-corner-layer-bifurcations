module
public import Resonant.Reduce.Basis

@[expose] public noncomputable section
namespace Corner.Crossing
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce
variable {B : Base N} {f g φ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V : ℝ → X B}

/-- Uniformity in the spatial variable follows from the closed physical domain. -/
lemma tube_event {P : ℝ → E N → Prop} (B : Base N) (h : ℝ)
    (hp : ∀ x ∈ B.d.closed, ∀ᶠ z : ℝ × E N in 𝓝 (h,x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 h, ∀ x ∈ B.d.closed, P t x := by
  let S := {z : ℝ × E N | P z.1 z.2}
  have hs : {h} ×ˢ B.d.closed ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = h := ht
    exact mem_interior_iff_mem_nhds.mpr (hp x hx)
  obtain ⟨A,D,ho,_,ht,hw,he⟩ := generalized_tube_lemma isCompact_singleton B.ok.compact
    isOpen_interior hs
  exact (ho.eventually_mem (ht (mem_singleton _))).mono fun t h' x hx =>
    interior_subset (he (show (t,x) ∈ A ×ˢ D from ⟨h',hw hx⟩))

def changeH (F : Family N) : Family N :=
  fun t x => fderiv ℝ (Function.uncurry F) (t,x) (1,0)

lemma changeH_deriv (hf : DifferentiableAt ℝ (Function.uncurry F) (t,x)) :
    HasDerivAt (fun s => F s x) (changeH F t x) t :=
  by exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

lemma changeH_cts (hf : ContDiffAt ℝ 1 (Function.uncurry F) (t,x)) :
    ContinuousAt (Function.uncurry (changeH F)) (t,x) :=
  (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

lemma strict_restrict (hs : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 (Function.uncurry F) (h,x))
    (hv : ∀ᶠ t in 𝓝 h, ∀ x : B.d.closed, F t x = V t x) :
    ∃ p : X B, HasStrictDerivAt V p h ∧ ∀ x : B.d.closed, changeH F h x = p x := by
  have hc : ContinuousOn (changeH F h) B.d.closed :=
    fun x hx => ((changeH_cts (hs x hx)).comp
      (f := fun y => (h,y)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  refine ⟨res B hc,?_,fun _ => rfl⟩
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt,hasStrictFDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff]
  intro c hc'
  have he : ∀ᶠ t in 𝓝 h, ∀ x ∈ B.d.closed,
      DifferentiableAt ℝ (Function.uncurry F) (t,x) ∧
      ‖changeH F t x - changeH F h x‖ < c := by
    refine tube_event B h (P := fun t x => DifferentiableAt ℝ (Function.uncurry F) (t,x) ∧
      ‖changeH F t x-changeH F h x‖ < c) ?_
    intro x hx
    have ht := changeH_cts (hs _ hx)
    have hh := (ht.sub (ht.comp (f := fun z : ℝ × E N => (h,z.2))
      (continuousAt_const.prodMk continuousAt_snd))).norm
    exact (((hs x hx).eventually (by simp)).mono fun _ ht =>
      ht.differentiableAt one_ne_zero).and (hh.eventually
        (gt_mem_nhds (by simpa using hc')))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp (he.and hv)
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ,hδ,?_⟩
  rintro ⟨a,b⟩ hab
  rw [← ball_prod_same, prodMk_mem_set_prod_eq] at hab
  refine (ContinuousMap.norm_le _ (mul_nonneg hc'.le (norm_nonneg _))).mpr fun x => ?_
  let g := fun t => F t x - t * changeH F h x
  have hg (t) (ht : t ∈ ball h δ) :
      HasDerivAt g (changeH F t x - changeH F h x) t := by
    simpa only [one_mul] using! (changeH_deriv ((hd _ ht).1 x x.2).1).sub
      ((hasDerivAt_id' t).mul_const (changeH F h x))
  have hb := (convex_ball h δ).norm_image_sub_le_of_norm_deriv_le (C := c)
    (fun _ ht => (hg _ ht).differentiableAt)
    (fun t ht => by rw [(hg t ht).deriv]; exact ((hd t ht).1 x x.2).2.le) hab.2 hab.1
  simp only [ContinuousMap.sub_apply,ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousMap.smul_apply,smul_eq_mul,res_apply,← (hd _ hab.1).2,← (hd _ hab.2).2]
  unfold g at hb
  convert hb using 2
  ring

end Corner.Crossing
