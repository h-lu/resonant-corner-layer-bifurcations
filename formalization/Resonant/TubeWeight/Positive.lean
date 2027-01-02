module
public import Resonant.TubeWeight.Local

@[expose] public noncomputable section
namespace Corner.TubeWeight
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N}   {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
open Locality
variable {d₂ : Data 2} {d₃ : Data 3} {D₂ : Set (E 2)} {D₃ : Set (E 3)}
  {f₃ : Revolution} {g₃ : Placement} {u₀ : Field N}

lemma common (hd : Geometry δ) (H : ∀ i, Layout δ (P₀ i) (𝓜 i)) :
    ∃ a ∈ Ioo 0 δ.r₀, ∀ t, |t| ≤ a → ∀ j x, 0 < (𝓜 j).b t x ∧ 0 < (𝓜 j).c t x := by
  have he := eventually_all.mpr fun j => ChartDomain.small (H j).frame
  obtain ⟨a,ha,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((continuous_abs.continuousAt.eventually (gt_mem_nhds
      (show |(0:ℝ)| < δ.r₀ by simpa using hd.tube.1))).and he)
  have hv (t : ℝ) (ht : |t| ≤ a) : |t| < δ.r₀ ∧
      ∀ j x, 0 < (𝓜 j).b t x ∧ 0 < (𝓜 j).c t x :=
    hu (by simpa [Metric.mem_closedBall,Real.dist_eq] using ht)
  exact ⟨a,⟨ha,(le_abs_self _).trans_lt (hv a (abs_of_pos ha).le).1⟩,fun t ht => (hv t ht).2⟩

lemma Extends.on_strip (hp : Pieces δ Γ P₀)
    (H : ∀ i, Layout δ (P₀ i) (𝓜 i)) (hu : Extends δ P₀ 𝓜 u₀)
    (ha : a < δ.r₀) (hw : ∀ t, |t| ≤ a → ∀ j x, 0 < (𝓜 j).b t x ∧ 0 < (𝓜 j).c t x)
    (hx : x₀ ∈ strip δ Γ a) : 0 < u₀ x₀ ∧ ContDiffAt ℝ ∞ u₀ x₀ := by
  obtain ⟨w,hw',t,ht,rfl⟩ := hx
  rw [hp.2.2] at hw'
  obtain ⟨j,⟨x,φ⟩,rfl⟩ := mem_iUnion.mp hw'
  have hl := (abs_le.mpr ht).trans_lt ha
  have hb := hw _ (abs_le.mpr ht) j x
  change 0 < u₀ (tube δ (P₀ j) (t,x,φ)) ∧ _
  refine ⟨by rw [hu j _ hl]; exact hb.1,?_⟩
  apply through (H j).smooth.contDiffAt ((H j).regular (t,x,φ) hb.1 hb.2)
  have hh : ContDiff ℝ ∞ (fun p : Slot => (𝓜 j).b p.1 p.2.1) :=
    (H j).frame.bs.comp (f := CylinderOp.pairOf) (contDiff_fst.prodMk contDiff_snd.fst)
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hl)]
    with q hq using hu j q hq

end Corner.TubeWeight
