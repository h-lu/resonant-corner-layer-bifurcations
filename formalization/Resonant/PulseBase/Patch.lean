module
public import Resonant.PulseBase.Local

@[expose] public noncomputable section
namespace Corner.PulseBase
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside Physical RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {T : Collar d} {L : Layout d} {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}

lemma pasted (hd : Geometry d) (hv : Calibrated v) (hl : Label d D)
    (ha : Inner v d (region T) univ T.ρ (cubeScale T) (ratio T) A)
    (hb : Inner v d (region T) ∅ T.ρ (cubeScale T) (ratio T) B) :
    Tube v d D T (patch (T.π ⁻¹' D) A B) := by
  let S := T.π ⁻¹' D
  have hs : Split (region T) S := projected_split hd hl T
  have h₀ : patch S A B 0 = branch v S (cubeScale T) := by
    ext x t
    by_cases hx : x ∈ S <;> simp [patch,NormalODE.blend,ha.lead,hb.lead,branch,hx]
  refine ⟨fun i => Both.paste hs ((ha.bound i).restrict inter_subset_left)
    ((hb.bound i).restrict sdiff_subset) (fun _ hx => ite_eq_left hx.2)
    (fun _ hx => ite_eq_right hx.2),h₀,?_,?_,?_⟩
  · rw [h₀]
    exact ends hv hs (scale_pos hd T) (fun _ hx => scale_cube hd hx)
  · rw [h₀]
    exact fun _ hx t => lead_equation hv S (scale_cube hd hx) t
  intro i x hx
  by_cases he : x ∈ S
  · apply step_local _ (ha.step i x hx)
    intro j
    exact (hs.yes.eventually_mem ⟨hx,he⟩).mono fun _ hz => ite_eq_left hz.2
  apply step_local _ (hb.step i x hx)
  intro j
  exact (hs.no.eventually_mem ⟨hx,he⟩).mono fun _ hz => ite_eq_right hz.2

lemma two_profiles (hd : Geometry d) (hv : Calibrated v) (T : Collar d) :
    ∃ A B, ∀ D, Label d D → Tube v d D T (patch (T.π ⁻¹' D) A B) := by
  have he (S : Set (E N)) (hs : Split (region T) S) :
      ∃ W, Inner v d (region T) S T.ρ (cubeScale T) (ratio T) W :=
    inner_exists hv hs (scale_pos hd T) (ratio_pos hd T) (fun _ hx => scale_cube hd hx)
      (coord_smooth T) (lap_smooth (smooth_mean hd T))
  obtain ⟨A,ha⟩ := he univ ⟨by simpa using region_open T,by simp⟩
  obtain ⟨B,hb⟩ := he ∅ ⟨by simp,by simpa using region_open T⟩
  exact ⟨A,B,fun D hl => pasted hd hv hl ha hb⟩


end Corner.PulseBase
