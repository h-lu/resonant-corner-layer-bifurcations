module
public import Resonant.Outside.Chart

/-! Uniform control of all directions used in a short segment.
The normal distance stays fixed while the foot point moves. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}
variable {f : Field N} {e a : E N} {k : ℕ}
namespace Collar
variable (T : Collar d)
variable {δ L : ℝ}

structure Control (T : Collar d) (e : E N) (δ h : ℝ) (p : E N × ℝ) : Prop where
  tube : infDist p.1 d.surface < T.R
  height : |p.2| < d.r₀
  interior : closedBall (T.X p) h ⊆ d.Ω
  inside : T.X p ∈ d.Ω
  diff : DifferentiableAt ℝ T.X p
  foot : ‖fderiv ℝ T.π p.1 e‖ ≤ 2
  speed : ‖fderiv ℝ T.X p (e,0)-e‖ ≤ 1/2
  gap : |fderiv ℝ (d.q ∘ T.X) p (e,0)| ≤ δ


lemma eventually_foot (hd : Geometry d) (hy : y ∈ d.surface) (hn : ‖e‖ = 1)
    (he : fderiv ℝ T.π y e = e) :
    ∀ᶠ x in 𝓝 y, ‖fderiv ℝ T.π x e‖ ≤ 2 := by
  have h : ContinuousAt (fun x => ‖fderiv ℝ T.π x e‖) y :=
    (((T.reg_base hd hy).2.continuousAt_fderiv (by decide)).clm_apply continuousAt_const).norm
  exact (h.eventually (gt_mem_nhds (show ‖fderiv ℝ T.π y e‖ < 2 by rw [he,hn]; norm_num))).mono
    fun _ h => le_of_lt h

lemma eventually_speed (hd : Geometry d) (hy : y ∈ d.surface)
    (he : fderiv ℝ T.π y e = e) :
    ∀ᶠ p in 𝓝 (y,(0:ℝ)), ‖fderiv ℝ T.X p (e,0)-e‖ ≤ 1/2 := by
  have hx := T.X_reg hd hy
  have h : ContinuousAt (fun p => ‖fderiv ℝ T.X p (e,0)-e‖) (y,0) :=
    (((hx.continuousAt_fderiv (by decide)).clm_apply continuousAt_const).sub
      continuousAt_const).norm
  have hb : ‖fderiv ℝ T.X (y,0) (e,0)-e‖ < 1/2 := by rw [T.X_deriv hd hy he]; norm_num
  exact (h.eventually (gt_mem_nhds hb)).mono fun _ h => le_of_lt h

lemma eventually_gap (hd : Geometry d) (hy : y ∈ d.surface) (hδ : 0 < δ)
    (he : fderiv ℝ T.π y e = e) (ht : fderiv ℝ d.q y e = 0) :
    ∀ᶠ p in 𝓝 (y,(0:ℝ)), |fderiv ℝ (d.q ∘ T.X) p (e,0)| ≤ δ := by
  have hx := T.X_reg hd hy
  have hb := T.X_base hd hy
  have hq : ContDiffAt ℝ 1 d.q (T.X (y,0)) := by
    rw [hb]
    exact (hd.gap_smooth _ hy.1).of_le (by simp)
  have h : ContinuousAt (fun p => |fderiv ℝ (d.q ∘ T.X) p (e,0)|) (y,0) :=
    (((hq.comp _ hx).continuousAt_fderiv (by decide)).clm_apply continuousAt_const).abs
  have hb' : |fderiv ℝ (d.q ∘ T.X) (y,0) (e,0)| < δ := by
    rw [fderiv_comp _ (hq.differentiableAt (by decide)) (hx.differentiableAt (by decide)),
      ContinuousLinearMap.comp_apply,T.X_deriv hd hy he,hb,ht,abs_zero]
    exact hδ
  exact (h.eventually (gt_mem_nhds hb')).mono fun _ h => le_of_lt h

lemma eventually_ball (hd : Geometry d) (hy : y ∈ d.surface) :
    ∀ᶠ p in 𝓝 ((y,(0:ℝ)),(0:ℝ)), closedBall (T.X p.1) p.2 ⊆ d.Ω := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hd.isOpen.mem_nhds (hd.surface_subset hy))
  have hc : ContinuousAt (fun p : (E N × ℝ) × ℝ => dist (T.X p.1) y + p.2) ((y,0),0) :=
    (((T.X_reg hd hy).continuousAt.comp_of_eq (x := ((y,(0:ℝ)),(0:ℝ))) continuousAt_fst rfl).dist continuousAt_const).add continuousAt_snd
  have hs : dist (T.X (y,0)) y + (0:ℝ) < r := by simpa [T.X_base hd hy] using hr
  filter_upwards [hc.eventually (gt_mem_nhds hs)] with p hdist
  intro z hz
  apply hsub
  rw [mem_ball]
  change dist (T.X p.1) y + p.2 < r at hdist
  exact (dist_triangle z (T.X p.1) y).trans_lt
    (by linarith only [mem_closedBall.mp hz,hdist])

lemma local_control (hd : Geometry d) (hy : y ∈ d.surface) (hδ : 0 < δ)
    (hn : ‖e‖ = 1) (he : fderiv ℝ T.π y e = e) (ht : fderiv ℝ d.q y e = 0) :
    ∀ᶠ p in 𝓝 ((y,(0:ℝ)),(0:ℝ)), T.Control e δ p.2 p.1 := by
  have h₀ : Tendsto (fun p : (E N × ℝ) × ℝ => p.1) (𝓝 ((y,0),0)) (𝓝 (y,0)) :=
    continuousAt_fst
  have hr : ∀ᶠ r in 𝓝 (0:ℝ), |r| < d.r₀ :=
    continuousAt_id.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < d.r₀ by simpa using hd.tube.1))
  filter_upwards [h₀.fst_nhds.eventually (T.near hd hy),h₀.snd_nhds.eventually hr,
    T.eventually_ball hd hy,h₀.eventually ((T.X_reg hd hy).eventually (by decide)),
    h₀.fst_nhds.eventually (T.eventually_foot hd hy hn he),h₀.eventually (T.eventually_speed hd hy he),
    h₀.eventually (T.eventually_gap hd hy hδ he ht)] with p hpt hpr hb hp h₁ h₂ h₃
  have hπ := (T.local_info _ hpt).2.2.2.1
  exact ⟨hpt,hpr,hb,T.interior hd hπ hpr,hp.differentiableAt (by decide),h₁,h₂,h₃⟩

end Collar
end Corner.Outside
