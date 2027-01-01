module
public import Resonant.Curve.First

@[expose] public noncomputable section
namespace Corner.Curve
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {d : Data 2} {D : Set (E 2)} {T : Collar d}
  {x y w e : E 2} {f : Field 2} {g u : ℝ → E 2} {F : E 2 → E 2}
  {a b c r s t h ρ z : ℝ} {v : Normal}
variable {U V : Family 2} {W J : Coeff 2} {A : Set (E 2)}

namespace Circuit
variable (H : Circuit d D g ρ)
include H

lemma potential (hd : Geometry d) (hD : Label d D) (hu : SmoothN d U) (W : Coeff 2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h →
      Function.Periodic ((build d g ρ U W).potential h z) period ∧
      ∀ x, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (build d g ρ U W).potential p.1 p.2.1 p.2.2) (h,z,x) := by
  obtain ⟨hs,hp⟩ := H.amplitude hd hD
  filter_upwards [hu,H.inside hd hD,self_mem_nhdsWithin] with h hh hi hpos z hz
  refine ⟨fun x => ?_,fun x => ?_⟩
  · simp only [build,hp x,H.periodic x]
  let F : ℝ × ℝ × ℝ → ℝ × E 2 := fun p =>
    (p.1,d.atR (g p.2.2) (p.1 * scale d g p.2.2 * p.2.1))
  have hf : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk ((H.smooth.comp contDiff_snd.snd).add
      ((contDiff_fst.mul (hs.comp contDiff_snd.snd)).mul contDiff_snd.fst |>.smul
        ((H.normal hd hD).1.comp contDiff_snd.snd)))
  have hx := hi z hz x
  exact (JetPull.Z_regular hd hpos hx (hh.2 _ hx)).comp (f := F) (h,z,x) hf.contDiffAt

theorem model_smooth (hd : Geometry d) (hD : Label d D) (hu : Reference v d D U)
    (hW : Expansion v d D U W) : ModelSmooth (build d g ρ U W) := by
  obtain ⟨hs,hp⟩ := H.amplitude hd hD
  obtain ⟨hf,hf',hb⟩ := H.first hd hD hW
  exact ⟨H.pos,period_pos,by
    intro f hf
    rcases hf with rfl|hf
    · exact ⟨H.smooth,H.periodic⟩
    rw [mem_singleton_iff] at hf
    rw [hf]
    exact H.normal hd hD,hs,hp,fun x =>
      ⟨length_pos hd (H.on hD _),H.speed hd hD x⟩,hf,hf',hb,
    gate_spec.1,gate_spec.2.1,gate_spec.2.2,H.potential hd hD hu.1 W⟩

theorem plane (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hu : Reference v d D U) (hW : Expansion v d D U W) :
    PlaneModel v d D (build d g ρ U W) := by
  refine ⟨H.model_smooth hd hD hu hW,rfl,H.inj,H.range_eq,fun _ => ⟨rfl,rfl⟩,?_⟩
  intro A hA hsub V hw
  have h := Shared.same hd hD hD hA Subset.rfl hsub hu hw
  exact JetPull.summed (M := build d g ρ U W) h hv (H.panel hd hD) hW
    ⟨fun _ => rfl,fun _ _ => rfl⟩

end Circuit

theorem model (hv : Calibrated v) (hd : Geometry d) (hD : Label d D) (hc : IsConnected D) :
    ∃ M, PlaneModel v d D M := by
  obtain ⟨g,ρ,H⟩ := circuit hd hD hc
  obtain ⟨U,hu⟩ := RefBuild.single_reference hv hd hD
  obtain ⟨W,hW⟩ := hu.2.2.2.1
  exact ⟨_,H.plane hv hd hD hu hW⟩

end Corner.Curve
