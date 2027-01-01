module
public import Resonant.Cluster.ComplexEquation
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}

namespace System
lemma Good.waveC (hg : P₀.Good r ζ) : ContDiffAt ℂ ω (P₀.wave r) ζ := by
  have hd : ContDiffAt ℂ ω P₀.drive ζ := P₀.liftC.contDiff.contDiffAt.sub contDiffAt_const
  have hs : ContDiffAt ℂ ω (P₀.source r) ζ :=
    contDiffAt_const.prodMk ((contDiffAt_const (c := (r:ℂ)⁻¹)).smul hd)
  exact (contDiffAt_const (c := (r:ℂ))).smul (hg.smooth.comp ζ (f := P₀.source r) hs)

lemma Good.correction (hg : P₀.Good r ζ) : ContDiffAt ℂ ω (P₀.zC r) ζ :=
  hg.waveC.sub P₀.liftC.contDiff.contDiffAt

lemma Good.out (hg : P₀.Good r ζ) : ContDiffAt ℂ ω (P₀.GC r) ζ :=
  P₀.matrix.contDiff.contDiffAt.add (P₀.extract.contDiff.contDiffAt.comp _
    (contDiffAt_const.add (hg.waveC.pow 2)))

lemma RealAt.waveR (hg : P₀.RealAt r ξ) : ContDiffAt ℝ ω (P₀.wR r) ξ :=
  (field B).re.contDiff.contDiffAt.comp ξ (((hg.1.waveC.restrict_scalars ℝ).comp ξ
    (f := (amp k).up) (amp k).up.contDiff.contDiffAt))

lemma RealAt.out (hg : P₀.RealAt r ξ) : ContDiffAt ℝ ω (P₀.GR r) ξ :=
  (amp k).re.contDiff.contDiffAt.comp ξ (((hg.1.out.restrict_scalars ℝ).comp ξ
    (f := (amp k).up) (amp k).up.contDiff.contDiffAt))

lemma RealAt.correction (hg : P₀.RealAt r ξ) : ContDiffAt ℝ ω (P₀.zR r) ξ :=
  (field B).re.contDiff.contDiffAt.comp ξ (((hg.1.correction.restrict_scalars ℝ).comp ξ
    (f := (amp k).up) (amp k).up.contDiff.contDiffAt))
end System

lemma AtSystem.frame (H : AtSystem β U c h u p I T D a s P₀)
    (he : BasisRep B T s e) :
    WFrame B.d U β.field c h I e := by
  obtain ⟨_,_,hs,_⟩ := H.selected.spectrum
  exact hs.frame H.square H.nz (H.selected.count H.positive) he.classical he.rep

lemma AtSystem.graph (H : AtSystem β U c h u p I T D a s P₀)
    (hr : ∀ᶠ η in 𝓝 ξ, P₀.RealAt r η) :
    GraphAt β h u T s p (P₀.wR r) (P₀.GR r) ξ :=
  ⟨H.selected.gap.pos,H.nz,hr.self_of_nhds.waveR.differentiableAt (by simp),
    hr.self_of_nhds.out.differentiableAt (by simp),hr.mono fun _ hi =>
      system_real H.selected.gap H.nz H.eq hi⟩


end Corner.Cluster
