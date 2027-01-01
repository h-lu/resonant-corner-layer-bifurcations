module
public import Resonant.FibreCurve.Realization
public import Resonant.TubeChart.Plane

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.TubeChart.Plane
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {δ₂ : Data 2} {Γ₂ : Set (E 2)}

lemma axial_plane_profile (hd : Geometry δ₂) (hΓ : Label δ₂ Γ₂) (hm : AxialPlaneModel ν δ₂ Γ₂ M) :
    Profile M := by
  have hs : ∀ x, M.γ x ∈ δ₂.surface :=
    fun x => hΓ.1 (hm.2.2.2.1 ▸ mem_range_self _)
  have hh := Strip.frame hm.1
  refine ⟨hh,fun t => ?_,fun t => ?_⟩
  · rw [(hm.2.2.2.2.1 t).1]
    exact Outside.normal_norm hd (hs t)
  · rw [(hm.2.2.2.2.1 t).1,Data.normal,real_inner_smul_left,
      surface_inner hd (hh.ga.differentiable (by simp) t).hasDerivAt hs,mul_zero]

lemma axial_plane_tube (hm : AxialPlaneModel ν δ₂ Γ₂ M) :
    tube δ₂ (fun x _ => M.γ x) = fun p => line M p.1 p.2.1 := by
  funext p
  rw [tube,line,(hm.2.2.2.2.1 p.2.1).1,Data.atR]

theorem axial_plane (hd : Geometry δ₂) (hΓ : Label δ₂ Γ₂) (hm : AxialPlaneModel ν δ₂ Γ₂ M) :
    Layout δ₂ (fun x _ => M.γ x) M := by
  have H := axial_plane_profile hd hΓ hm
  refine ⟨hm.1,?_,fun x _ => (hm.2.2.2.2.1 x).2,⟨fun _ => H.gp,fun _ _ => rfl⟩,
    fun _ _ _ => rfl,?_,?_,?_⟩
  · rintro _ ⟨⟨x,φ⟩,rfl⟩
    exact hΓ.1 (hm.2.2.2.1 ▸ mem_range_self _)
  · intro x hx y hy φ _ θ _ he
    exact ⟨hm.2.2.1 hx hy he,fun h => by simp [hm.2.1] at h⟩
  · rw [axial_plane_tube hm]
    exact H.smooth
  · rw [axial_plane_tube hm]
    exact fun _ => H.plane hm.2.1
end Corner.TubeChart
