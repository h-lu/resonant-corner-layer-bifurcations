module
public import Resonant.Confinement.Mass

@[expose] public noncomputable section
namespace Corner.Confinement
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}
open Compass
variable {δ ρ : ℝ}
open Corner.Orientation Passage
variable {η κ : ℝ} {G : Strip.Axis → Wave}


def Width (v : Normal) (M : Cylinder) (S : Scale) (c h ε δ : ℝ) :=
  16 * δ^2 * (1+(cap S c+1)) < ((h*speed v M/2)*ε)^2 * (period/2)

lemma projection (H : BandAt v M S L c C h) (hn : NearEnergy v M L c h n 0)
    (hu : PairFrame v M L h n 0 u) (hf : rapidWave f)
    (ha : |a-waveCompare v M h n 0| ≤ h*speed v M/2)
    (he : Corner.Duo.Residual M h ((H.valid.bound S).problem 0).T a δ (Meridian.lift S hf))
    (hε : 0 < ε) (ht : Width v M S c h ε δ) :
    waveNorm (Quartic.project u (star u) f) ≤ ε := by
  let B := H.valid.bound S
  obtain ⟨R⟩ := resolve (B.problem 0)
  have hc := move (H.cluster hn R) ha
  choose b hb hr using (B.data H.scale 0).entry R (Orbit.regular B 0)
  have he' (σ : Bool) : CMode v M h 0 (L h n 0 σ) (b (ix n σ)) := by
    rw [read H R n σ]
    exact hb _
  have h₁ := he' false
  have h₂ := he' true
  have hh := (H.toFine.adjacent hn).1
  have hne : ix n false ≠ ix n true := by
    rw [ix_low hh,ix_high hh]
    omega
  have F : Quartic.Duo (b (ix n false)) (b (ix n true)) :=
    ⟨h₁.1,h₂.1,h₁.2.1,h₂.2.1,orth_fields R.basis hr _ _ hne⟩
  have ho := outside hc (travel hu) F (Quartic.covering hu h₁) (Quartic.covering hu h₂) (hr _) (hr _) hf
  exact small hc he ((travel hu).project hf).1 ho hε ht

theorem estimate (hv : Calibrated v) (hm : ModelSmooth M)
    (H : BandAt v M S L c C h) (hn : NearEnergy v M L c h n 0)
    (hu : PairFrame v M L h n 0 u) (ho : Oriented ξ u) (hf : Test ξ f ε)
    (ha : |a-waveCompare v M h n 0| ≤ h*speed v M/2) (hT : Flux.Trial v M S h 1 a δ f G)
    (hε : 0 < ε) (hs : ε ≤ 1/8) (ht : Width v M S c h ε (Flux.errorFactor M * δ)) :
    |L h n 0 true - L h n 0 false| ≤ 2*ε ∧ waveNorm (f-u) ≤ 127*ε := by
  have hr : 0 < h*speed v M/2 := half_pos (mul_pos H.valid.hp (pos_speed hv hm))
  have hr' : h*speed v M/2 ≤ 1 := by linarith [H.speed_bound]
  have h₁ := hT.pair hT.conjugate hv H.scale hm H.valid (right_mem_Icc.mpr zero_le_one)
    (independent S hf hs)
  have h₂ := hT.residual hv H.scale hm H.valid (right_mem_Icc.mpr zero_le_one)
  rw [Rungs.endpoint] at h₁ h₂
  refine ⟨(separate H hn ha h₁ (mul_pos hr hε)
    (mul_lt_of_lt_one_right hr (by linarith)) ht).trans ?_,
    hf.stable (travel hu) ho hs (projection H hn hu hf.rapid ha h₂ hε ht)⟩
  gcongr
  exact mul_le_of_le_one_left hε.le hr'


end Corner.Confinement
