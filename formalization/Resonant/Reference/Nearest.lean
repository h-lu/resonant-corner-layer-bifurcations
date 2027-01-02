module
public import Resonant.Reference.Defining

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical
variable {p q : Field N} {z n u : E N} {s t a b : ℝ} {K S : Set (E N)}

def ray (d : Data N) (y : E N) (t : ℝ) := y + t • inward d y
def bdryDist (d : Data N) (x : E N) := infDist x (frontier d.Ω)
def foot (d : Data N) (x : E N) :=
  Classical.epsilon (fun y => y ∈ frontier d.Ω ∧ bdryDist d x = dist x y)
def depth (d : Data N) (x : E N) := ⟪inward d (foot d x),x-foot d x⟫
def coords (d : Data N) (x : E N) := (foot d x,depth d x)

lemma ray_dist (hd : Geometry d) (hy : y ∈ frontier d.Ω) (t : ℝ) :
    dist (ray d y t) y = |t| := by
  rw [ray,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,inward_norm hd hy,mul_one]

lemma nearest_normal (hd : Geometry d) (hy : y ∈ frontier d.Ω)
    (he : bdryDist d x = dist x y) :
    ∃ s, x = ray d y s ∧ |s| = bdryDist d x := by
  obtain ⟨p,hf,hp⟩ := wall_def hd hy
  let F := fun z => ‖z-x‖^2
  have hmin : IsLocalMinOn F {z | p z = p y} y := by
    filter_upwards [self_mem_nhdsWithin,
      (hp.around hd hf).filter_mono nhdsWithin_le_nhds] with z hz h
    have hz' := h.1.mpr (Eq.trans hz hp.zero)
    have hb : dist x y ≤ dist x z := he.ge.trans (infDist_le_dist_of_mem hz')
    rw [dist_comm,dist_eq_norm,dist_comm,dist_eq_norm] at hb
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  have hs : ContDiffAt ℝ 1 F y := (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have ht := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq
  obtain ⟨a,b,hab,hg⟩ := (show IsLocalExtrOn F {z | p z = p y} y from Or.inl hmin).exists_multipliers_of_hasStrictFDerivAt_1d
    (hf.hasStrictFDerivAt hp.diff.hasFDerivAt (by simp)) (hs.hasStrictFDerivAt ht (by simp))
  have eqn (u : E N) : a * fderiv ℝ p y u + b * (2 * ⟪y-x,u⟫) = 0 := by
    simpa [two_mul,inner_sub_left] using DFunLike.congr_fun hg u
  have hb : b ≠ 0 := by
    intro he
    have ha := eqn (gradient p y)
    rw [he,zero_mul,add_zero] at ha
    exact hab (Prod.ext ((mul_eq_zero.mp ha).resolve_right (grad_dir_pos hp.nz).ne') he)
  let t := -(a/(2*b)) * ‖gradient p y‖
  have hx : x = ray d y t := by
    rw [ray,hp.inward_eq hd hy,into,← sub_eq_iff_eq_add',smul_neg,smul_smul]
    apply ext_inner_right ℝ
    intro u
    have hn := norm_pos_iff.mpr hp.nz
    rw [inner_neg_left,real_inner_smul_left,inner_gradient_left,
      show t * ‖gradient p y‖⁻¹ = -(a/(2*b)) by unfold t; field_simp,neg_mul,neg_neg,
      ← neg_sub y x,inner_neg_left]
    field_simp
    linarith only [eqn u]
  exact ⟨t,hx,(ray_dist hd hy t).symm.trans (by rw [he,← hx])⟩

lemma foot_info (hd : Geometry d) (x : E N) :
    foot d x ∈ frontier d.Ω ∧ bdryDist d x = dist x (foot d x) :=
  Classical.epsilon_spec (isClosed_frontier.exists_infDist_eq_dist (wall_nonempty hd) x)

lemma foot_ray (hd : Geometry d) (x : E N) :
    x = ray d (foot d x) (depth d x) ∧ |depth d x| = bdryDist d x := by
  obtain ⟨hy,he⟩ := foot_info hd x
  obtain ⟨s,hs,ha⟩ := nearest_normal hd hy he
  have h : depth d x = s := by
    have hu : x-foot d x = s • inward d (foot d x) := sub_eq_iff_eq_add'.mpr hs
    rw [depth,hu,real_inner_smul_right,real_inner_self_eq_norm_sq,inward_norm hd hy,one_pow,mul_one]
  rwa [h, and_iff_left ha]

lemma coords_base (hd : Geometry d) (hy : y ∈ frontier d.Ω) : coords d y = (y,0) := by
  have h : bdryDist d y = 0 := infDist_zero_of_mem hy
  exact Prod.ext (dist_eq_zero.mp ((foot_info hd y).2.symm.trans h)).symm
    (abs_eq_zero.mp ((foot_ray hd y).2.trans h))

lemma foot_limit (hd : Geometry d) (hy : y ∈ frontier d.Ω) :
    Tendsto (coords d) (𝓝 y) (𝓝 (y,0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ball_mem_nhds y (half_pos hε)] with x hx
  have ht : bdryDist d x ≤ dist x y := infDist_le_dist_of_mem hy
  rw [coords,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,(foot_ray hd x).2]
  have hu := (foot_info hd x).2
  rw [mem_ball] at hx
  constructor
  · linarith [dist_triangle (foot d x) x y,dist_comm (foot d x) x]
  linarith

end Corner.RefBuild
