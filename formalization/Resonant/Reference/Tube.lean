module
public import Resonant.Reference.Ratio
public import Resonant.Reference.Inside
public import Resonant.Zoom.Components

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

open Outside Physical
variable {T : Collar d} {D : Set (E N)} {W : Coeff N} {l : ℕ}


lemma projected_split (hd : Geometry d) (hD : Label d D) (T : Collar d) :
    Split (region T) (T.π ⁻¹' D) := by
  have hc (x : E N) (hx : x ∈ region T) :
      ∀ᶠ z in 𝓝 x, z ∈ region T ∧ (T.π z ∈ D ↔ T.π x ∈ D) := by
    have hp := (T.local_info _ hx).2.2.1.continuousAt
    filter_upwards [(region_open T).eventually_mem hx,
      hp.eventually (Zoom.same_component hd (foot_mem hx))] with z hz hm
    exact ⟨hz,Zoom.label_iff hD (foot_mem hx) (hm (foot_mem hz))⟩
  exact ⟨isOpen_iff_mem_nhds.mpr fun x hx => (hc x hx.1).mono fun _ hz =>
    ⟨hz.1,hz.2.mpr hx.2⟩,isOpen_iff_mem_nhds.mpr fun x hx =>
    (hc x hx.1).mono fun _ hz => ⟨hz.1,hz.2.not.mpr hx.2⟩⟩

lemma smooth_mean (hd : Geometry d) (T : Collar d) : Smooth (region T) d.p :=
  fun _ hx => hd.mean_smooth _ (subset_closure (T.local_info _ hx).1)

def Tube (v : Normal) (d : Data N) (D : Set (E N)) (T : Collar d) (W : Coeff N) :=
  Inner v d (region T) (T.π ⁻¹' D) T.ρ (cubeScale T) (ratio T) W

lemma tube_exists (hd : Geometry d) (hv : Calibrated v) (hD : Label d D) (T : Collar d) :
    ∃ W, Tube v d D T W :=
  inner_exists hv (projected_split hd hD T) (scale_pos hd T) (ratio_pos hd T)
    (fun _ hx => scale_cube hd hx) (coord_smooth T) (lap_smooth (smooth_mean hd T))

lemma Tube.at_surface (hw : Tube v d D T W) (hd : Geometry d) (hD : Label d D)
    (hy : y ∈ d.surface) : W 0 y = W₀ v d D y := by
  rw [Inner.lead hw,branch,Zoom.W_value hd hD hy]
  unfold scaled
  simp only [cubeScale,ratio_at hd T hy,mem_preimage,(T.base hd hy).2,
    (Zoom.root_laws (hd.positive _ hy)).2.1]

lemma Tube.eq_residual (hw : Tube v d D T W) (hd : Geometry d)
    (hx : x ∈ region T) (hh : 0 < h) (l : ℕ) :
    residual d (inside d T.ρ W l) h x = h^(l+1) * leftover d T.ρ W l h x :=
  Inner.residual hw (region_open T) (coord_smooth T) (smooth_mean hd T) hx (coord_unit hd hx)
    (ratio_mul hd hx) hh l

end Corner.RefBuild
