module
public import Resonant.ShapeStrip.Block

@[expose] public noncomputable section
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}

namespace Block
variable (B : Block v P)

lemma frame (hr : ρ ∈ P.I) : Frame (B.Y ρ) := Strip.frame (B.smooth hr)

lemma tube :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ ρ ∈ B.K, ∀ x,
      0 < (B.Y ρ).b (t * (B.Y ρ).a x) x ∧ 0 < (B.Y ρ).c (t * (B.Y ρ).a x) x := by
  let f (q : ℝ × Plane) := (q.2,q.1 * ShapeAngle.radius P q.2.1 q.2.2)
  let G (t : ℝ) (q : Plane) := 0 < (B.Y q.1).b (t * (B.Y q.1).a q.2) q.2 ∧
    0 < (B.Y q.1).c (t * (B.Y q.1).a q.2) q.2
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q ∈ B.K ×ˢ Icc 0 period, G t q := by
    apply (B.compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro q hq
    have hp : q ∈ ShapeODE.Sector P.I := ⟨B.inside hq.1,trivial⟩
    have ha : ContinuousAt (Function.uncurry (ShapeAngle.radius P)) q :=
      ((ShapeAngle.radius_smooth B.family _ hp.1).2 q.2).continuousAt
    have hf : ContinuousAt f (0,q) := continuousAt_snd.prodMk (continuousAt_fst.mul
      (ha.comp (f := Prod.snd) (x := (0,q)) continuousAt_snd))
    have ht : f (0,q) = (q,0) := by simp [f]
    have hu := (ShapeMetric.radial_width B.family).smooth _ hp
    have hv := (ShapeMetric.radial_stretch B.family).smooth _ hp
    rw [← ht] at hu hv
    have hz := ShapeMetric.nonzero B.family hp
    have hb : 0 < Function.uncurry (ShapeMetric.width P) (f (0,q)) := ht.symm ▸ hz.1
    have hc : 0 < Function.uncurry (ShapeMetric.stretchX P) (f (0,q)) := ht.symm ▸ hz.2.1
    exact ((hu.continuousAt.comp hf).eventually (lt_mem_nhds hb)).and
      ((hv.continuousAt.comp hf).eventually (lt_mem_nhds hc))
  filter_upwards [he] with t ht ρ hr x
  have hg := B.frame (B.inside hr)
  have hp : Function.Periodic (fun x => G t (ρ,x)) period := by
    intro y
    simp only [G,hg.per y,hg.bp _ y,hg.cp _ y]
  obtain ⟨y,hy,hxy⟩ := hp.exists_mem_Ico₀ Meridian.positive x
  exact Eq.mpr hxy (ht (ρ,y) ⟨hr,Ico_subset_Icc_self hy⟩)

structure Regular (ρ h : ℝ) : Prop extends OpTime.Regular (B.Y ρ) h where
  shape : ρ ∈ P.I

lemma regular : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ B.K, B.Regular ρ h := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp B.tube
  filter_upwards [self_mem_nhdsWithin,Strip.log_pos,Strip.shrink.eventually (gt_mem_nhds hδ)]
    with h hh hl hsmall ρ hr
  have hp : 0 < h := hh
  have hbc (p : Plane) (k : InBand h p) : 0 < valB (B.Y ρ) h p ∧ 0 < valC (B.Y ρ) h p := by
    have hk : h*p.1 ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left k hp.le).trans_lt hsmall
    have hbg := hb hk ρ hr p.2
    rwa [valB,valC,radius,mul_right_comm]
  have hj (p : Plane) : ContDiffAt ℝ ∞ (Function.uncurry (pot (B.Y ρ))) (h,p) :=
    (ShapeSum.joint_raw B.choice.toChosen B.profiles B.family (B.inside hr) hp p.1 p.2).comp
      (f := fun q => (ρ,q)) (h,p) (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨⟨⟨B.frame (B.inside hr),hp,hl,fun p k => (hbc p k).1,fun p k => (hbc p k).2,
    fun z _ => ShapeSum.periodic B.profiles B.family (B.inside hr) B.θ B.α h z,
    fun p _ => (hj p).comp (f := fun y => (h,y)) p (contDiffAt_const.prodMk contDiffAt_id)⟩,
    fun p _ => hj p⟩,B.inside hr⟩

def OpenAt (ρ h : ℝ) := ∀ᶠ q : Plane in 𝓝 (ρ,h), B.Regular q.1 q.2

lemma open_at : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ interior B.K, B.OpenAt ρ h := by
  obtain ⟨δ,hδ,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp B.regular
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh ρ hr
  filter_upwards [continuousAt_fst.eventually (mem_interior_iff_mem_nhds.mp hr),
    continuousAt_snd.eventually (isOpen_Ioo.eventually_mem hh)] with q hq hq'
  exact ht hq' _ hq
end Block

end Corner.ShapeStrip
