module
public import Resonant.Confinement.Shift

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


lemma outside (H : Cluster R M h a r K i j) (E : Quartic.Duo u (star u))
    (F : Quartic.Duo e d) (he : Spans u (star u) e) (hd : Spans u (star u) d)
    (hi : Meridian.Rep (Meridian.unit • R.basis i) e)
    (hj : Meridian.Rep (Meridian.unit • R.basis j) d) (hf : rapidWave f) :
    Corner.Duo.Outside R a r (Meridian.lift S hf)
      (Meridian.lift S (E.project hf).1) := by
  have hw := E.project hf
  have hz (k) (hk : k = i ∨ k = j) :
      Corner.Duo.coeff R (Meridian.lift S hw.1) k = 0 := by
    rcases hk with rfl|rfl
    · exact orth_coord hi hw.1 (hw.span E he)
    exact orth_coord hj hw.1 (hw.span E hd)
  refine ⟨fun k hk => hz k (H.outer k hk),fun k => ?_⟩
  by_cases hk : k = i ∨ k = j
  · exact Or.inr (hz k hk)
  left
  have h₁ := Compass.change_basis E F he hd E.fst (show Spans u (star u) u from ⟨1,0,by simp⟩)
  have h₂ := Compass.change_basis E F he hd E.snd
    (show Spans u (star u) (star u) from ⟨0,1,by simp⟩)
  have hzero {y} (hy : Spans e d y) : ⟪R.basis k,rep y⟫_ℂ = 0 := by
    obtain ⟨x,z,rfl⟩ := hy
    rw [← ((hi.smul x).add (hj.smul z)).val,inner_add_right,inner_smul_right,inner_smul_right,
      inner_smul_right,inner_smul_right,R.basis.orthonormal.2 (not_or.mp hk).1,
      R.basis.orthonormal.2 (not_or.mp hk).2]
    ring
  have hb := (Meridian.read (Meridian.mem hf)).sub
    (((Meridian.read (Meridian.mem E.fst)).smul (bracket u f)).add
      ((Meridian.read (Meridian.mem E.snd)).smul (bracket (star u) f)))
  change ⟪R.basis k,rep (Quartic.project u (star u) f)⟫_ℂ = ⟪R.basis k,rep f⟫_ℂ
  rw [Quartic.project,← hb.val,inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,
    hzero h₁,hzero h₂]
  ring


end Corner.Confinement
