module
public import Resonant.Cluster.BandOn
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
open Crossing Isolate Up
open LogBounds (ref)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {O : Opens Y} {K : Set Y} {α : Y → ℝ} {H : Y → System B k}
    {A₀ : Y → Frame B k} {f₀ g₀ : Y → X B} {ξ₀ : Y → E k} {ζ₀ : Y → ComplexAmp k}

lemma AtSystem.parts_acts {P : System B k} {ζ : ComplexAmp k}
    (C : AtSystem β U c h u p I T D a s P) (hg : P.Good r ζ) :
    let w := P.wave r ζ
    let G := P.GC r ζ
    Acts h u ((field B).re w) (β.density * P.frame ((amp k).re G) -
      (P.error + ((field B).re w * (field B).re w - (field B).im w * (field B).im w))) ∧
    Acts h u ((field B).im w) (β.density * P.frame ((amp k).im G) -
      (2:ℝ) • ((field B).re w * (field B).im w)) := by
  obtain ⟨hr,hi⟩ := system_complex C.selected.gap C.nz C.eq hg
  have h₁ := hr.2
  have h₂ := hi.2
  have ht : put T s = P.frame := by rw [C.eq]; rfl
  have he : p = P.error := by rw [C.eq]; rfl
  rw [ht,he,re_sq,sq,sq] at h₁
  rw [ht,im_sq] at h₂
  exact ⟨h₁,h₂⟩

structure WaveOn (β : Weight B) (U : Family N) (c : Line) (ε : ℝ)
    (O : Opens Y) (α : Y → ℝ) (H : Y → System B k) (r : ℝ) (ζ : Y → ComplexAmp k) : Prop
    extends BandOn β U c ε O α H where
  amplitude : ContDiffOn ℝ ∞ ζ (O : Set Y)
  valid : ∀ y ∈ O, (H y).Good r (ζ y)
  wave : ContDiffOn ℝ ∞ (fun y => (H y).wave r (ζ y)) (O : Set Y)
  output : ContDiffOn ℝ ∞ (fun y => (H y).GC r (ζ y)) (O : Set Y)

namespace WaveOn
variable (C : WaveOn β U c ε O α H r ζ₀)
include C

lemma panels (n : ℕ) :
    Panel O B n (fun y => (field B).re ((H y).wave r (ζ₀ y))) ∧
    Panel O B n (fun y => (field B).im ((H y).wave r (ζ₀ y))) := by
  induction n with
  | zero => exact ⟨(field B).re.contDiff.comp_contDiffOn C.wave,
      (field B).im.contDiff.comp_contDiffOn C.wave⟩
  | succ n ih =>
    have hv (L : ComplexAmp k →L[ℝ] E k) := (density_panel O β n).mul
      (frame_panel (A₀ := fun y => (H y).frame) (C.columns n)
        (L.contDiff.comp_contDiffOn C.output))
    have ha := (C.forcing n).add ((ih.1.mul ih.1).sub (ih.2.mul ih.2))
    have hb := (ih.1.mul ih.2).smul (contDiffOn_const (c := (2:ℝ)))
    constructor
    · apply C.rise_panel ih.1 ((hv (amp k).re).sub ha)
      intro y hy
      obtain ⟨_,_,_,_,_,h⟩ := C.data y hy
      exact (h.parts_acts (C.valid _ hy)).1
    · apply C.rise_panel ih.2 ((hv (amp k).im).sub hb)
      intro y hy
      obtain ⟨_,_,_,_,_,h⟩ := C.data y hy
      exact (h.parts_acts (C.valid _ hy)).2

lemma correction (n : ℕ) :
    Panel O B n (fun y => (field B).re ((H y).zC r (ζ₀ y))) ∧
    Panel O B n (fun y => (field B).im ((H y).zC r (ζ₀ y))) := by
  have hv (L : ComplexAmp k →L[ℝ] E k) :=
    frame_panel (A₀ := fun y => (H y).frame) (C.columns n)
      (L.contDiff.comp_contDiffOn C.amplitude)
  simp only [System.zC,map_sub,System.liftC,RealForm.re_extend,RealForm.im_extend]
  exact ⟨(C.panels n).1.sub (hv (amp k).re),(C.panels n).2.sub (hv (amp k).im)⟩
end WaveOn


end Corner.Cluster
