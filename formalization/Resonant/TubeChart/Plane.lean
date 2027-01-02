module
public import Resonant.TubeChart.Profile

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


variable {δ₂ : Data 2} {Γ₂ : Set (E 2)}

lemma plane_profile (hd : Geometry δ₂) (hΓ : Label δ₂ Γ₂) (hm : PlaneModel ν δ₂ Γ₂ M) :
    Profile M := by
  have hs : ∀ x, M.γ x ∈ δ₂.surface :=
    fun x => hΓ.1 (hm.2.2.2.1 ▸ mem_range_self _)
  have hh := Strip.frame hm.1
  refine ⟨hh,fun t => ?_,fun t => ?_⟩
  · rw [(hm.2.2.2.2.1 t).1]
    exact Outside.normal_norm hd (hs t)
  · rw [(hm.2.2.2.2.1 t).1,Data.normal,real_inner_smul_left,
      surface_inner hd (hh.ga.differentiable (by simp) t).hasDerivAt hs,mul_zero]

lemma plane_tube (hm : PlaneModel ν δ₂ Γ₂ M) :
    tube δ₂ (fun x _ => M.γ x) = fun p => line M p.1 p.2.1 := by
  funext p
  rw [tube,line,(hm.2.2.2.2.1 p.2.1).1,Data.atR]

lemma Profile.plane (H : Profile M) (hh : M.toroidal = false)
    (hb : 0 < M.b p.1 p.2.1) (hc : 0 < M.c p.1 p.2.1) :
    OrthogonalTube.Regular M (fun p => line M p.1 p.2.1) p := by
  have hd := H.smooth.differentiable (by simp) p
  unfold OrthogonalTube.Regular
  rw [(OrthogonalTube.rad hd).unique (dr M p.1 p.2.1), (OrthogonalTube.tan hd).unique (H.dt p.1 p.2.1),
    independent (a := line M) hd]
  exact ⟨by simp [hh],CylinderOp.speed_pos H.toFrame hc,hb,
    by rw [real_inner_self_eq_norm_sq,H.unit,one_pow],H.square _ _,by simp [hh],
    H.perp _ _,inner_zero_right _,inner_zero_right _⟩

theorem plane (hd : Geometry δ₂) (hΓ : Label δ₂ Γ₂) (hm : PlaneModel ν δ₂ Γ₂ M) :
    Layout δ₂ (fun x _ => M.γ x) M := by
  have H := plane_profile hd hΓ hm
  refine ⟨hm.1,?_,fun x _ => (hm.2.2.2.2.1 x).2,⟨fun _ => H.gp,fun _ _ => rfl⟩,
    fun _ _ _ => rfl,?_,?_,?_⟩
  · rintro _ ⟨⟨x,φ⟩,rfl⟩
    exact hΓ.1 (hm.2.2.2.1 ▸ mem_range_self _)
  · intro x hx y hy φ _ θ _ he
    exact ⟨hm.2.2.1 hx hy he,fun h => by simp [hm.2.1] at h⟩
  · rw [plane_tube hm]
    exact H.smooth
  · rw [plane_tube hm]
    exact fun _ => H.plane hm.2.1


end Corner.TubeChart
