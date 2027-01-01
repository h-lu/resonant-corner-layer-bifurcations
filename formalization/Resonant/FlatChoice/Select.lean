module
public import Resonant.FlatChoice.Spatial
public import Resonant.WindowArea.Counts

@[expose] public noncomputable section
namespace Corner.FlatChoice
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 500000
open Physical Nonlinear Folds Reduce Away
variable {N n k j : ℕ} {d : Data N} {B : Base N} {v : Normal}
    {D : Set (E N)} {U Y : Family N} {u w : Field N} {a b c h K θ M : ℝ}

lemma Chosen.sign (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hr : Reference v d D U) (H : Chosen d U Y) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Solves d h (Y h) ∧ ProfileSign d D (Y h) := by
  filter_upwards [H.1,H.2 (1+1),Zoom.close_sign hd hv hD hr one_pos]
    with h hi hb hh using ⟨hi.2,hh _ hb⟩

lemma Chosen.layers (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hr : Reference v d D U) (H : Chosen d U Y) (ho : Orders n θ) :
    ∀ᶠ B in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), Layer d D B n θ h (Y h) := by
  filter_upwards [Zoom.converse_single hd hv hD hr ho] with b hb
  filter_upwards [H.1,H.2 (1+m₀ n θ),hb] with h hi h₀ hh using hh _ hi.2 h₀

lemma Chosen.select (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hr : Reference v d D U) (H : Chosen d U Y) (hw : D.Nonempty → Weyl v d D Y) :
    Select v d D U Y := ⟨H.flat hd hr,H.sign hv hd hD hr,fun _ _ => H.layers hv hd hD hr,hw⟩

lemma Chosen.index {W : Coeff N} (hc : Comparison v d D U W) (H : Chosen d U Y)
    (hne : D.Nonempty) : Weyl v d D Y := by
  obtain ⟨C,hC,he⟩ := (hc.2 hne).2.1 1 one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [H.1,H.2 2,he] with h hi hs hh
  rw [Real.rpow_two] at hs
  obtain ⟨n,z,hn,h,_⟩ := hh _ hi.2 (by rwa [one_mul])
  exact ⟨n,hn.1,h⟩

variable {d₂ : Data 2} {D₂ : Set (E 2)} {U₂ : Family 2}

theorem plane (hv : Calibrated v) (hd : Geometry d₂) (hD : Label d₂ D₂)
    (hr : Reference v d₂ D₂ U₂) : ∃ u, Chosen d₂ U₂ u ∧ FlatOn d₂ univ u U₂ ∧
    (∀ᶠ h in 𝓝[>] (0:ℝ), Solves d₂ h (u h) ∧ ProfileSign d₂ D₂ (u h)) ∧
    ∀ M θ, Orders M θ → ∀ᶠ B in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), Layer d₂ D₂ B M θ h (u h) := by
  obtain ⟨u,hu⟩ := diagonal hd (SmallRoot.plane hv hd hD hr)
  exact ⟨u,hu,hu.flat hd hr,hu.sign hv hd hD hr,fun _ _ => hu.layers hv hd hD hr⟩

theorem plane_results (hv : Calibrated v) (hd : Geometry d₂)
    (hw : ∀ D, Label d₂ D → D.Nonempty → ∀ U, Reference v d₂ D U →
      ∀ u, Chosen d₂ U u → Weyl v d₂ D u) : PlaneResults v d₂ := by
  refine ⟨⟨referenceExists v hv d₂ hd,fun D hD U hr => ?_⟩,WindowArea.plane_counts hv hd⟩
  obtain ⟨u,hu,_⟩ := plane hv hd hD hr
  exact ⟨u,hu.select hv hd hD hr fun hn => hw D hD hn U hr u hu⟩

end Corner.FlatChoice
