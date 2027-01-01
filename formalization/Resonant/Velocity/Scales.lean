module
public import Resonant.Velocity.Majorant
public import Resonant.Reference.Ratio
public import Resonant.Reference.Preliminary
public import Resonant.Reference.Region

@[expose] public noncomputable section
namespace Corner.Velocity
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
open Compression
variable {U : Family N} {W : Coeff N} {p q c C M A B L : ℝ} {F G : Line}
structure Scales (d : Data N) (B : ℝ) : Prop where
  pos : 0 < B
  upper : ∀ y ∈ d.surface, Zoom.root d y ≤ B
  lower : ∀ y ∈ d.surface, (Zoom.root d y)⁻¹ ≤ B
  gap : ∀ y ∈ d.surface, ∀ r ∈ window d, |d.q (d.atR y r)| ≤ B*|r|

lemma scales (hd : Geometry d) : ∃ B, Scales d B := by
  obtain ⟨T⟩ := collar hd
  have hr : ContinuousOn (Zoom.root d) d.surface :=
    fun _ hy => (Zoom.kappa_around hd hy).self_of_nhds.2.continuousAt.continuousWithinAt
  obtain ⟨b,hb,hu⟩ := RefBuild.compact_upper hd.surface_compact hr
  obtain ⟨a,_,hl⟩ := RefBuild.compact_upper hd.surface_compact
    (hr.inv₀ (fun _ hy => (root_pos hd hy).ne'))
  have hq := RefBuild.ratio_smooth hd T
  obtain ⟨c,_,hg⟩ := RefBuild.compact_upper (RefBuild.band_compact hd)
    (p := fun x => |RefBuild.ratio T x|) (fun x hx =>
      (hq _ (RefBuild.band_region T hx)).continuousAt.abs.continuousWithinAt)
  refine ⟨max (max b a) c,lt_max_of_lt_left (lt_max_of_lt_left hb),
    fun _ hy => (hu _ hy).trans (le_max_of_le_left (le_max_left ..)),
    fun _ hy => (hl _ hy).trans (le_max_of_le_left (le_max_right ..)),?_⟩
  intro y hy r hr
  have hx := RefBuild.at_band hd T hy (abs_le.mpr hr)
  rw [RefBuild.ratio_mul hd (RefBuild.band_region T hx),
    (T.inverse _ hy r (short T hr)).1,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hg _ hx).trans (le_max_right ..)) (abs_nonneg r)

def scaled (d : Data N) (y : E N) (t : ℝ) := t / Zoom.root d y

lemma width_mul (d : Data N) (h : ℝ) (y : E N) (t : ℝ) :
    width d h y*t = h*scaled d y t := by unfold width scaled; ring

lemma Scales.arg (hb : Scales d B) (hd : Geometry d) (hy : y ∈ d.surface) (t : ℝ) :
    |scaled d y t| ≤ B*|t| := by
  rw [scaled,div_eq_inv_mul,abs_mul,abs_of_pos (inv_pos.mpr (root_pos hd hy))]
  exact mul_le_mul_of_nonneg_right (hb.lower _ hy) (abs_nonneg _)

lemma Scales.weighted (hb : Scales d B) (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h)
    (hr : width d h y*t ∈ window d) :
    weight d h (d.atR y (width d h y*t)) ≤ 1 + B*(B*|t|) := by
  have hq := hb.gap _ hy _ hr
  rw [weight]
  refine add_le_add le_rfl ((div_le_iff₀ hh).mpr (hq.trans ?_))
  rw [width_mul,abs_mul,abs_of_pos hh]
  calc
    _ ≤ B*(h*(B*|t|)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb.arg hd hy t) hh.le) hb.pos.le
    _ = _ := by ring


end Corner.Velocity
