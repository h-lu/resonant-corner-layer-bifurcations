module
public import Resonant.Shell.Geometry
public import Resonant.Locality.Taylor
public import Resonant.Means.Jets

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}

lemma quad_smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ quadrupole x := by
  have hf : ContDiffAt ℝ ∞ (fun y : E N => inner ℝ (pole N) y / ‖y‖) x :=
    (contDiffAt_const.inner ℝ contDiffAt_id).div (contDiffAt_id.norm ℝ hx)
      (norm_ne_zero_iff.mpr hx)
  exact ((contDiffAt_const.mul (hf.pow 2)).sub contDiffAt_const).div_const _

lemma seed_smooth (hc : ContDiff ℝ ∞ χ) :
    Smooth (shell N).closed (seed N k I χ) := by
  intro x hx
  have hs : ContDiffAt ℝ ∞ (fun y : E N => ‖y‖ - 1) x :=
    (contDiffAt_id.norm ℝ (closed_ne hx)).sub contDiffAt_const
  exact ((((hc.contDiffAt.comp x hs).neg).mul (hs.pow (k+2))).mul
    (quad_smooth (closed_ne hx))).div_const _

abbrev seeded (N k : ℕ) (I : ℝ) (χ : Line) := (shell N).mean (seed N k I χ)

lemma seed_geometry (hN : 2 ≤ N) (hs : SeedOK v N k I χ) : Geometry (seeded N k I χ) :=
  Means.mean_geometry (geometry hN) (seed_smooth hs.2.2.2.2.1)

lemma seed_surface : (seeded N k I χ).surface = sphere N := surface

lemma full_label (he : d.surface = sphere N) : Label d (sphere N) := by
  rw [← he]
  exact ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset ..⟩

lemma jet_alpha (hj : SphereJets v d k I χ) (hx : x ∈ sphere N) : alpha v d x = v.a := by
  have hk := (Locality.normals (d := d) (e := shell N) hj.2.2.1 hx).1
  rw [alpha,hk,kappa hx,Real.one_rpow,mul_one]

lemma seed_jets (hs : SeedOK v N k I χ) : SphereJets v (seeded N k I χ) k I χ :=
  ⟨hs,full_label seed_surface,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

end Corner.Shell
