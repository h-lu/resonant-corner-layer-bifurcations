module
public import Resonant.Reference.Orientation
public import Resonant.Reference.Distance

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical
variable {p q : Field N} {z n u : E N} {s t a b : ℝ} {K S : Set (E N)}

lemma frame_on_plane (hd : Geometry d) (hp : Defines d p (foot d x))
    (hf : ContDiffAt ℝ ∞ p (foot d x)) (hc : DifferentiableAt ℝ (coords d) x)
    (v : E N) :
    fderiv ℝ (frame p) (coords d x) (fderiv ℝ (coords d) x v) = plane v := by
  have hh := ((frame_reg hf hp.nz (depth d x)).differentiableAt (by simp)).hasFDerivAt.comp x
    hc.hasFDerivAt
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (0:ℝ) x)
  exact DFunLike.congr_fun (hh.fderiv.symm.trans
    ((frame_right hd hp hf hc.continuousAt).fderiv_eq.trans ht.fderiv)) v

lemma frame_second (hp : Defines d p y) (hf : ContDiffAt ℝ ∞ p y) (s : ℝ)
    (w : E N × ℝ) :
    (fderiv ℝ (frame p) (y,s) w).2 = fderiv ℝ p y w.1 := by
  have hh := ((flow_reg hf hp.nz s).differentiableAt (by simp)).hasFDerivAt
  have h := hh.prodMk (hp.diff.hasFDerivAt.comp _ hasFDerivAt_fst)
  exact congrArg Prod.snd (DFunLike.congr_fun h.fderiv w)

lemma coords_reg (hd : Geometry d) (hc : DifferentiableAt ℝ (coords d) x) :
    ContDiffAt ℝ ∞ (coords d) x := by
  obtain ⟨p,hf,hp⟩ := wall_def hd (foot_info hd x).1
  refine (invert_frame hd hp hf hc.continuousAt ?_).1
  let L := fderiv ℝ (frame p) (coords d x)
  apply (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr
  rintro ⟨v,t⟩
  let u := gradient p (foot d x)
  let w := plane ((t / fderiv ℝ p (foot d x) u) • u)
  have hu : (L w).2 = t := by
    unfold L coords
    rw [frame_second hp hf]
    unfold w plane
    dsimp
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ (grad_dir_pos hp.nz).ne']
  refine ⟨fderiv ℝ (coords d) x (v - (L w).1) + w,?_⟩
  change L (_ + w) = _
  rw [map_add,show L (fderiv ℝ (coords d) x _) = _ from frame_on_plane hd hp hf hc _]
  exact Prod.ext (sub_add_cancel ..) ((zero_add _).trans hu)

lemma depth_deriv (hd : Geometry d) (hc : DifferentiableAt ℝ (coords d) x) :
    gradient (depth d) x = inward d (foot d x) := by
  obtain ⟨p,hf,hp⟩ := wall_def hd (foot_info hd x).1
  have hπ : DifferentiableAt ℝ (foot d) x := hc.fst
  have hr : DifferentiableAt ℝ (depth d) x := hc.snd
  have hi := (into_reg (k := ∞) (by simpa using hf) hp.nz).differentiableAt (by simp)
  have he : ∀ᶠ y in 𝓝 x, into p (foot d y) = inward d (foot d y) :=
    (hπ.continuousAt.eventually (hp.around hd hf)).mono fun y hy =>
      ((hy.2 (foot_info hd y).1).inward_eq hd (foot_info hd y).1).symm
  rw [← he.self_of_nhds]
  refine distance_grad (π := foot d) (ν := into p ∘ foot d) hr hπ (hi.comp x hπ)
    (he.mono fun y hy => (congrArg norm hy).trans (inward_norm hd (foot_info hd y).1))
    (he.mono fun y hy => ?_) ?_
  · rw [Function.comp_apply,hy]
    exact (foot_ray hd y).1.symm
  intro v
  have hz : p ∘ foot d =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    (hπ.continuousAt.eventually (hp.around hd hf)).mono fun y hy => hy.1.mp (foot_info hd y).1
  have ha : fderiv ℝ p (foot d x) (fderiv ℝ (foot d) x v) = 0 :=
    DFunLike.congr_fun (((hp.diff.hasFDerivAt.comp x hπ.hasFDerivAt).fderiv.symm.trans
      hz.fderiv_eq).trans (hasFDerivAt_const 0 x).fderiv) v
  rw [Function.comp_apply,into,inner_neg_left,real_inner_smul_left,inner_gradient_left,ha,
    mul_zero,neg_zero]

end Corner.RefBuild
